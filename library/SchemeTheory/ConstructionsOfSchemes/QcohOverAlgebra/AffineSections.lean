/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohOverAlgebra/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.FiniteType
public import Preliminaries.SitesAndSheaves.QuasiCompact.ModuleFilteredColimitSections
public import SchemeTheory.ConstructionsOfSchemes.FPAlgebraSheaf.Locality
public import SchemeTheory.MorphismsOfSchemes.QcohOverAlgebra.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness

/-!
# The sections of a finite-type quasi-coherent module over an algebra sheaf

Let `A` be a quasi-coherent sheaf of commutative `𝒪_X`-algebras on a scheme `X` and let `N` be a
quasi-coherent `A`-module of finite type. Over an affine open `U` of `X` the sections `Γ(N, U)` form
a finite `A(U)`-module.

## Main definitions

* `DCAG.AlgebraicGeometry.QcohOverAlgebra.baseModule`: The `𝒪_X`-module underlying a module `N` over
  the sheaf of rings of an algebra sheaf `A`.
* `DCAG.AlgebraicGeometry.QcohOverAlgebra.moduleSections`: The `A(U)`-module structure on the
  sections of `N` over `U`.

## Main results

* `DCAG.AlgebraicGeometry.QcohOverAlgebra.span_eq_top_of_generatesLocally`: A finite family of
  sections generating `N` locally over an affine open spans the sections over that open.
* `DCAG.AlgebraicGeometry.QcohOverAlgebra.module_finite_sections_of_generatesLocally`: If a finite
  family of sections of `N` generates it locally over an affine open `U`, then `Γ(N, U)` is a finite
  `A(U)`-module.
* `DCAG.AlgebraicGeometry.QcohOverAlgebra.exists_affineCover_module_finite`: A quasi-coherent
  `A`-module of finite type has finite sections over the members of some affine open cover of `X`.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 0H88](https://stacks.math.columbia.edu/tag/0H88)
* [Stacks Project, Tag 01LN](https://stacks.math.columbia.edu/tag/01LN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RelativeSpec DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.QcohOverAlgebra

/-! ### Clearing denominators -/

/-- Let `ρ : M → M'` be semilinear over a localization `S → S'` at `g`, with every element of its
kernel annihilated by a power of `g`. If `ρ t` is a linear combination of the images of a finite
family, then a power of `g` multiplies `t` into the span of the family. -/
private theorem exists_pow_smul_mem_span {S S' M M' : Type*} [CommRing S] [CommRing S']
    [Algebra S S']
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S' M'] (g : S)
    [IsLocalization.Away g S'] (ρ : M →+ M') (hρ : ∀ y z, ρ (y • z) = algebraMap S S' y • ρ z)
    (hker : ∀ z, ρ z = 0 → ∃ k : ℕ, g ^ k • z = 0) {ι : Type*} [Fintype ι] (s : ι → M) (t : M)
    (a : ι → S') (ha : ∑ i, a i • ρ (s i) = ρ t) :
    ∃ n : ℕ, g ^ n • t ∈ Submodule.span S (Set.range s) := by
  obtain ⟨⟨_, m, rfl⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers g) a
  choose c hc using fun i ↦ RingHom.mem_range.mp (hb i)
  obtain ⟨k, hk⟩ := hker (g ^ m • t - ∑ i, c i • s i) (by
    rw [map_sub, map_sum, hρ, ← ha, Finset.smul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hρ, hc i, smul_smul, Algebra.smul_def])
  refine ⟨k + m, ?_⟩
  rw [pow_add, mul_smul, sub_eq_zero.mp ((smul_sub ..).symm.trans hk)]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-! ### The sections over an affine open -/

variable {X : Scheme.{u}}

/-- The `𝒪_X`-module underlying a module `N` over the sheaf of rings of an algebra sheaf `A`. -/
noncomputable def baseModule (A : AlgebraSheaf X)
    (N : SheafOfModules.{u} (AlgebraSheaf.ringSheaf A)) : X.Modules :=
  (SheafOfModules.restrictScalars.{u} (AlgebraSheaf.structureMap A)).obj N

/-- The `A(U)`-module structure on the sections of `N` over `U`. -/
@[instance_reducible]
noncomputable def moduleSections (A : AlgebraSheaf X)
    (N : SheafOfModules.{u} (AlgebraSheaf.ringSheaf A)) (U : X.Opens) :
    Module ↥(AlgebraSheaf.sections A U) Γ(baseModule A N, U) :=
  inferInstanceAs (Module ↥((AlgebraSheaf.ringSheaf A).obj.obj (op U)) ↥(N.val.obj (op U)))

variable (A : AlgebraSheaf X) (N : SheafOfModules.{u} (AlgebraSheaf.ringSheaf A))

/-- `N` is quasi-coherent as an `𝒪_X`-module. -/
theorem isQuasicoherent_baseModule [A.IsQuasicoherent] [N.IsQuasicoherent] :
    (baseModule A N).IsQuasicoherent :=
  isQuasicoherent_restrictScalars (AlgebraSheaf.structureMap A) ‹A.IsQuasicoherent› N

/-- Restriction of sections of `N` is semilinear over restriction of sections of `A`. -/
theorem restrictₗ_smul {U V : X.Opens} (h : U ≤ V) (a : ↥(AlgebraSheaf.sections A V))
    (x : Γ(baseModule A N, V)) :
    letI := moduleSections A N U
    letI := moduleSections A N V
    letI := moduleOfLE (baseModule A N) h
    restrictₗ (baseModule A N) h (a • x) =
      (A.right.obj.map (homOfLE h).op).hom a • restrictₗ (baseModule A N) h x :=
  N.val.map_smul (homOfLE h).op a x

/-- If the restriction of a section `t` to a standard open `D(g)` of an affine open `U` is a
combination of the restrictions of a finite family, then a power of `g` multiplies `t` into the span
of the family. -/
private theorem exists_pow_smul_mem_span_sections [A.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*} [Fintype ι] (s : ι → Γ(baseModule A N, U))
    (t : Γ(baseModule A N, U)) (g : Γ(X, U))
    (a : ι → ↥(AlgebraSheaf.sections A (X.basicOpen g)))
    (ha : letI := moduleSections A N (X.basicOpen g)
      letI := moduleOfLE (baseModule A N) (X.basicOpen_le g)
      ∑ i, a i • restrictₗ (baseModule A N) (X.basicOpen_le g) (s i) =
        restrictₗ (baseModule A N) (X.basicOpen_le g) t) :
    letI := moduleSections A N U
    ∃ n : ℕ, (A.hom.hom.app (op U)).hom g ^ n • t ∈
      Submodule.span ↥(AlgebraSheaf.sections A U) (Set.range s) := by
  let := moduleSections A N U
  let := moduleSections A N (X.basicOpen g)
  let := moduleOfLE (baseModule A N) (X.basicOpen_le g)
  let := AlgebraSheaf.algebraRestrict A (X.basicOpen_le g)
  have := DCAG.FPAlgebraSheaf.isLocalization_away_sections A hU g
  have := isQuasicoherent_baseModule A N
  have := isLocalizedModule_restrictₗ (baseModule A N) hU g rfl (X.basicOpen_le g)
  refine exists_pow_smul_mem_span _
    (restrictₗ (baseModule A N) (X.basicOpen_le g)).toAddMonoidHom
    (restrictₗ_smul A N (X.basicOpen_le g)) (fun z hz ↦ ?_) s t a ha
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
    (restrictₗ (baseModule A N) (X.basicOpen_le g))).mp hz
  exact ⟨k, (congrArg (· • z) (map_pow (A.hom.hom.app (op U)).hom g k)).symm.trans hk⟩

/-- A finite family of sections generating `N` locally over an affine open spans the sections over
that open. -/
theorem span_eq_top_of_generatesLocally [A.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*} [Fintype ι]
    (s : ι → Γ(baseModule A N, U))
    (hs : DCAG.SheafOfModules.GeneratesLocally (Opens.grothendieckTopology ↥X) N.val s) :
    letI := moduleSections A N U
    Submodule.span ↥(AlgebraSheaf.sections A U) (Set.range s) = ⊤ := by
  let := moduleSections A N U
  refine eq_top_iff.mpr fun t _ ↦ ?_
  let φ : Γ(X, U) →+* ↥(AlgebraSheaf.sections A U) := (A.hom.hom.app (op U)).hom
  let J : Set Γ(X, U) := {g | ∃ n : ℕ, φ g ^ n • t ∈
    Submodule.span ↥(AlgebraSheaf.sections A U) (Set.range s)}
  have hJ : Ideal.span J = ⊤ := by
    refine hU.self_le_iSup_basicOpen_iff.mp fun x hx ↦ ?_
    obtain ⟨S, hS, hcov⟩ := hs U (𝟙 U) t
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hx
    obtain ⟨a, ha⟩ := hcov (X.basicOpen g) (homOfLE (X.basicOpen_le g))
      (S.downward_closed hf (homOfLE hgV))
    exact Opens.mem_iSup.mpr
      ⟨⟨g, exists_pow_smul_mem_span_sections A N hU s t g a ha⟩, hxg⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (φ '' J) ?_ t ?_
  · exact (Ideal.map_span φ J).symm.trans ((congrArg (Ideal.map φ) hJ).trans (Ideal.map_top φ))
  · rintro ⟨_, g, hg, rfl⟩
    exact hg

/-- If a finite family of sections of `N` generates it locally over an affine open `U`, then
`Γ(N, U)` is a finite `A(U)`-module. -/
theorem module_finite_sections_of_generatesLocally [A.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*} [Fintype ι]
    (s : ι → Γ(baseModule A N, U))
    (hs : DCAG.SheafOfModules.GeneratesLocally (Opens.grothendieckTopology ↥X) N.val s) :
    letI := moduleSections A N U
    Module.Finite ↥(AlgebraSheaf.sections A U) Γ(baseModule A N, U) := by
  classical
  let := moduleSections A N U
  refine ⟨⟨Finset.image s Finset.univ, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact span_eq_top_of_generatesLocally A N hU s hs

/-- A quasi-coherent `A`-module of finite type has finite sections over the members of some
affine open cover of `X`. -/
theorem exists_affineCover_module_finite [A.IsQuasicoherent] [N.IsQuasicoherent]
    [N.IsFiniteType] :
    ∃ (κ : Type u) (W : κ → X.Opens), IsOpenCover W ∧ (∀ j, IsAffineOpen (W j)) ∧
      ∀ j, letI := moduleSections A N (W j)
        Module.Finite ↥(AlgebraSheaf.sections A (W j)) Γ(baseModule A N, W j) := by
  classical
  have := DCAG.SheafOfModules.isFiniteTypeSections_of_isFiniteType
    (J := Opens.grothendieckTopology ↥X) N
  obtain ⟨κ₀, W₀, hcov₀, hgen⟩ :=
    DCAG.SheafOfModules.IsFiniteTypeSections.exists_generators
      (J := Opens.grothendieckTopology ↥X) (M := N.val)
  have hcov₀' : IsOpenCover W₀ := (Opens.coversTop_iff _ W₀).mp hcov₀
  refine ⟨_, _, X.isBasis_affineOpens.isOpenCover_mem_and_le hcov₀',
    fun p ↦ p.2.1, fun p ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := hgen p.1.2
  exact module_finite_sections_of_generatesLocally A N p.2.1
    (fun i ↦ N.val.restrictₛₗ (homOfLE p.2.2).op (s i))
    (DCAG.SheafOfModules.generatesLocally_restrict (homOfLE p.2.2) hs)

end DCAG.AlgebraicGeometry.QcohOverAlgebra
