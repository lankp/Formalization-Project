/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TorComputation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Preliminaries.DividedPowerAlgebra.TateResolution.Existence

/-!
# The projective resolution given by a Tate resolution

A Tate resolution of $S$ over $R$ is, as a complex, a resolution of $S$ by free $R$-modules.

## Main definitions

* `DividedPowers.TateResolution.Resolution.complex`: the complex of free $R$-modules.
* `DividedPowers.TateResolution.Resolution.projectiveResolution`: the projective resolution of $S$.

## References

* [Stacks Project, Tag 09PQ](https://stacks.math.columbia.edu/tag/09PQ)
-/

@[expose] public noncomputable section

namespace DividedPowers.TateResolution

open CategoryTheory Limits CategoryTheory.MonoidalCategory

universe u

namespace Resolution

variable {R S σ : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {φ : MvPolynomial σ R →ₐ[R] S} (T : Resolution R S σ φ)

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict
  Resolution.dga

/-- The differential from degree $i + 1$ to degree $i$. -/
def differentialAt (i : ℕ) : T.grade (i + 1) →ₗ[R] T.grade i :=
  (T.differential.comp (T.grade (i + 1)).subtype).codRestrict
    (T.grade i) (fun x ↦ IsDifferentialGradedAlgebra.d_mem
      (𝒜 := T.grade) (d := T.differential) x.2)

/-- The complex of the homogeneous parts. -/
def complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun i ↦ ModuleCat.of R (T.grade i))
    (fun i ↦ ModuleCat.ofHom (T.differentialAt i)) fun i ↦ by
      ext x
      exact IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := T.grade) (d := T.differential) x

/-- The complex is exact in positive degrees. -/
theorem range_differentialAt_succ (i : ℕ) :
    LinearMap.range (T.differentialAt (i + 1)) = LinearMap.ker (T.differentialAt i) := by
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    ext y
    change T.differential (T.differential y.1) = 0
    exact IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := T.grade) (d := T.differential) y.1
  · intro x hx
    obtain ⟨y, hy, hdy⟩ := T.exact_positive (i + 1) x.1 (by lia) x.2
      (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
    exact ⟨⟨y, hy⟩, Subtype.ext hdy⟩

/-- The augmentation on the part of degree $0$. -/
def augmentationAtZero : T.grade 0 →ₗ[R] S :=
  (T.augmentation.toLinearMap).comp (T.grade 0).subtype

/-- The kernel of the augmentation in degree $0$ is the image of the differential. -/
theorem range_differentialAt_zero :
    LinearMap.range (T.differentialAt 0) = LinearMap.ker (T.augmentationAtZero) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    change T.augmentation (T.differential y.1) = 0
    exact T.augmentation_differential y.1
  · intro x hx
    obtain ⟨y, hy, hdy⟩ := T.exact_zero x.1 x.2 hx
    exact ⟨⟨y, hy⟩, Subtype.ext hdy⟩

/-- The augmentation is surjective in degree $0$. -/
theorem surjective_augmentation_gradeZero (hφ : Function.Surjective φ) :
    Function.Surjective fun x : T.grade 0 ↦ T.augmentation x.1 := by
  intro s
  obtain ⟨p, rfl⟩ := hφ s
  exact ⟨⟨T.coefficient p, (T.degree_zero _).2 ⟨p, rfl⟩⟩,
    DFunLike.congr_fun T.augmentation_coefficient p⟩

/-- The complex is exact in positive degrees. -/
theorem complex_exactAt_succ (n : ℕ) : (T.complex).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' (T.complex) (n + 2) (n + 1) n
    (by simp only [ChainComplex.prev]; rfl) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', complex]
  rw [show n + 2 = (n + 1) + 1 by lia, ChainComplex.of_d, ChainComplex.of_d]
  exact T.range_differentialAt_succ n

/-- The homology of the complex vanishes in positive degrees. -/
theorem isZero_complex_homology_succ (n : ℕ) :
    IsZero ((T.complex).homology (n + 1)) :=
  (T.complex_exactAt_succ n).isZero_homology

/-- The augmentation as a homomorphism of complexes to $S$ in degree $0$. -/
def augmentationHom :
    T.complex ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R S) := by
  let C := T.complex
  let Dc := (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R S)
  let f0 : C.X 0 ⟶ Dc.X 0 := ModuleCat.ofHom
    ((T.augmentation.toLinearMap).comp (T.grade 0).subtype)
  let f1 : C.X 1 ⟶ Dc.X 1 := 0
  refine ChainComplex.mkHom C Dc f0 f1 ?_ ?_
  · ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, f1, zero_comp]
    change 0 = T.augmentation (T.differential x.1)
    exact (T.augmentation_differential x.1).symm
  · intro n _
    exact ⟨0, (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      (ModuleCat.of R S) (n + 1) (by lia)).eq_of_tgt _ _⟩

/-- The augmentation is an isomorphism on the homology of degree $0$. -/
private theorem quasiIsoAt_zero_augmentationHom (hφ : Function.Surjective φ) :
    QuasiIsoAt T.augmentationHom 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff]
  let S₁ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1 0 0).obj (T.complex)
  let S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1 0 0).obj
      ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R S))
  let c := ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1 0 0).map (T.augmentationHom))
  have htgt : ∀ i j, ((ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R S)).d i j = 0 := fun _ _ ↦ by rw [HomologicalComplex.single_obj_d]
  have htgtf : S₂.f = 0 := htgt 1 0
  have htgtg : S₂.g = 0 := htgt 0 0
  have hexact : (ShortComplex.mk S₁.f c.τ₂ (by
      rw [← c.comm₁₂, htgtf, comp_zero])).Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact T.range_differentialAt_zero
  exact (ShortComplex.quasiIso_iff_of_zeros' c rfl htgtf htgtg).2
    ⟨hexact, (ModuleCat.epi_iff_surjective _).2 (T.surjective_augmentation_gradeZero hφ)⟩

/-- The augmentation is an isomorphism on the homology of positive degrees. -/
private theorem quasiIsoAt_succ_augmentationHom (i : ℕ) :
    QuasiIsoAt T.augmentationHom (i + 1) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h₁ := T.isZero_complex_homology_succ i
  have h₂ : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R S)).homology (i + 1)) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact ChainComplex.exactAt_succ_single_obj _ _
  rw [h₁.eq_of_src (HomologicalComplex.homologyMap T.augmentationHom (i + 1)) 0]
  exact (isIsoZero_iff_source_target_isZero _ _).2 ⟨h₁, h₂⟩

/-- The projective resolution of $S$ given by a Tate resolution. -/
def projectiveResolution (hφ : Function.Surjective φ) :
    ProjectiveResolution (ModuleCat.of R S) where
  complex := T.complex
  projective i :=
    letI : Module.Free R (T.grade i) := T.free i
    ModuleCat.projective_of_free (Module.Free.chooseBasis R (T.grade i))
  π := T.augmentationHom
  quasiIso := by
    rw [quasiIso_iff]
    rintro (_ | i)
    · exact T.quasiIsoAt_zero_augmentationHom hφ
    · exact T.quasiIsoAt_succ_augmentationHom i

end Resolution

end DividedPowers.TateResolution
