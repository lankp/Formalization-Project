/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The standard covering of projective space

Let `R` be a commutative ring.

## Main definitions

* `DCAG.ProjectiveCohomology.chart`: the standard opens of the projective space of dimension `n`
  over `R`.

## Main results

* `DCAG.ProjectiveCohomology.isAffineOpen_iInf_chart`,
  `DCAG.ProjectiveCohomology.isAffineOpen_iInf_basicOpen_X`: the finite intersections of standard
  opens are affine.
* `DCAG.ProjectiveCohomology.isZero_Hgroup_of_lt`: the cohomology of a quasi-coherent module on the
  projective space of dimension `n` vanishes above the degree `n`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DCAG.ProjectiveCohomology

/-! ### Finite intersections of standard opens of `Proj` -/

section Proj

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The intersection of the standard opens `D₊(fᵢ)` of a homogeneous spectrum, `i` in a finite set,
is the standard open of the product of the `fᵢ`. -/
@[ega "II 2.3.3" "more general"]
theorem biInf_basicOpen_eq_basicOpen_prod {ι : Type*} (t : Finset ι) (f : ι → A) :
    (⨅ i ∈ t, Proj.basicOpen 𝒜 (f i)) = Proj.basicOpen 𝒜 (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, ih, Finset.prod_insert ha, Proj.basicOpen_mul]

/-- An intersection of finitely many standard opens of `Proj` is the standard open of the product of
the defining elements. -/
@[ega "II 2.3.3" "more general"]
theorem iInf_basicOpen_eq_basicOpen_prod {ι : Type*} [Fintype ι] (f : ι → A) :
    (⨅ i, Proj.basicOpen 𝒜 (f i)) = Proj.basicOpen 𝒜 (∏ i, f i) := by
  simpa using biInf_basicOpen_eq_basicOpen_prod 𝒜 Finset.univ f

end Proj

/-! ### The charts of `Proj R[T₀, …, Tₙ]` -/

section Polynomial

variable (R : Type u) [CommRing R]

/-- A nonempty product of homogeneous coordinates is homogeneous of positive degree. -/
theorem prod_X_mem_degree {n r : ℕ} (s : Fin (r + 1) → Fin (n + 1)) :
    (∏ k, MvPolynomial.X (s k) : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (r + 1) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun k => (MvPolynomial.X (s k) : MvPolynomial (Fin (n + 1)) R)) (fun _ => 1)
    (fun k _ => MvPolynomial.isHomogeneous_X R (s k))

/-- Every finite intersection of the coordinate standard opens of `Proj R[T₀, …, Tₙ]` is an affine
open. -/
theorem isAffineOpen_iInf_basicOpen_X {n r : ℕ} (s : Fin (r + 1) → Fin (n + 1)) :
    IsAffineOpen (⨅ k, Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X (s k))) := by
  rw [iInf_basicOpen_eq_basicOpen_prod]
  exact Proj.isAffineOpen_basicOpen _ _ (prod_X_mem_degree R s) (Nat.succ_pos r)

end Polynomial

/-! ### The charts of the library's projective space over a ring -/

section Relative

variable (n : ℕ) (R : CommRingCat.{u})

/-- The projection of the projective space over a ring `R` to that over the integers is affine. -/
theorem isAffineHom_toIntegralAtUniverse :
    IsAffineHom (projectiveSpaceOver.toIntegralAtUniverse n (Spec R)) :=
  AlgebraicGeometry.isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback _ _) (isAffineHom_of_isAffine (terminal.from (Spec R)))

/-- The `i`-th standard open of the projective space of dimension `n` over `R`. -/
def chart (i : Fin (n + 1)) : (projectiveSpaceOverRing n R).Opens :=
  projectiveSpaceOver.toIntegralAtUniverse n (Spec R) ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
      (MvPolynomial.X i)

/-- Preimages of opens commute with intersections over a finite index set. -/
theorem preimage_biInf {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type*} (t : Finset ι)
    (U : ι → Y.Opens) : g ⁻¹ᵁ (⨅ i ∈ t, U i) = ⨅ i ∈ t, g ⁻¹ᵁ U i := by
  rw [← Finset.inf_eq_iInf, ← Finset.inf_eq_iInf]
  exact map_finset_inf (Opens.comap g.base.hom) t U

/-- Preimages of opens commute with finite intersections. -/
theorem preimage_iInf {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type*} [Finite ι]
    (U : ι → Y.Opens) : g ⁻¹ᵁ (⨅ i, U i) = ⨅ i, g ⁻¹ᵁ U i := by
  cases nonempty_fintype ι
  simpa using preimage_biInf g Finset.univ U

/-- The standard opens cover the projective space. -/
theorem iSup_chart_eq_top : (⨆ i, chart n R i) = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top (ULift.{u} ℤ) n)

/-- Each standard chart of projective `n`-space over a ring is an affine open. -/
theorem isAffineOpen_chart (i : Fin (n + 1)) : IsAffineOpen (chart n R i) :=
  have := isAffineHom_toIntegralAtUniverse n R
  IsAffineHom.isAffine_preimage _
    (Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X (ULift.{u} ℤ) i) one_pos)

/-- A finite intersection of standard opens of the projective space over a ring is affine. -/
theorem isAffineOpen_iInf_chart {r : ℕ} (s : Fin (r + 1) → Fin (n + 1)) :
    IsAffineOpen (⨅ k, chart n R (s k)) := by
  have := isAffineHom_toIntegralAtUniverse n R
  have := IsAffineHom.isAffine_preimage (f := projectiveSpaceOver.toIntegralAtUniverse n (Spec R))
    _ (isAffineOpen_iInf_basicOpen_X (ULift.{u} ℤ) s)
  exact (congrArg IsAffineOpen (preimage_iInf _ _)).mp this

/-- The projective space over a separated scheme is separated. -/
theorem isSeparated_projectiveSpaceOver (S : Scheme.{u}) [Scheme.IsSeparated S] :
    Scheme.IsSeparated (projectiveSpaceOver n S) := by
  have hP : IsSeparated (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
    dsimp [projectiveSpaceAtUniverse]
    infer_instance
  refine ⟨?_⟩
  have heq : terminal.from (projectiveSpaceOver n S) =
      pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) ≫
        terminal.from S := terminal.hom_ext _ _
  rw [heq]
  infer_instance

/-- **Stacks 01YS.** The cohomology of a quasi-coherent module on the projective space of dimension
`n` over a ring vanishes above the degree `n`. -/
@[stacks 01YS "clause (2), vanishing above the dimension", ega "III 2.2.2" "(ii), P^n case"]
theorem isZero_Hgroup_of_lt (F : (projectiveSpaceOverRing n R).Modules) [F.IsQuasicoherent]
    (q : ℕ) (hq : n < q) :
    IsZero (Hgroup (projectiveSpaceOverRing n R).ringCatSheaf ⊤ q F) := by
  have := isSeparated_projectiveSpaceOver n (Spec R)
  have : IsAffineHom
      (pullback.diagonal (terminal.from (projectiveSpaceOverRing n R))) := inferInstance
  exact DCAG.Cohomology.FiniteCover.isZero_Hgroup_of_finite_affine_cover
    (projectiveSpaceOverRing n R) F (chart n R) (isAffineOpen_chart n R) ⊤
    (iSup_chart_eq_top n R) q (by lia)

end Relative

end DCAG.ProjectiveCohomology

end
