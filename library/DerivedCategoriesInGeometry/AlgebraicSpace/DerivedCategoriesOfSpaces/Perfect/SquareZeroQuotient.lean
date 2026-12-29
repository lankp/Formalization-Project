/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineDerivedAssociated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Perfect.SheafHomZeroDifferential
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.RelativelyPerfectHomWindow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SheafHomBaseChangePseudoCoherentCounterexample
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SheafHomStructureSheaf
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Preliminaries.HomologicalAlgebra.ShortComplex.Exact

/-!
# The quotient by a square-zero element on an affine algebraic space

Let `U` be an affine object of the big fppf site, `R` its ring of global functions, and `x ∈ R`
with `x² = 0` whose annihilator is `x R`.  Then `R ⧸ x` has the periodic free resolution
`⋯ ⟶ R ⟶ R ⟶ R` (every differential multiplication by `x`), and the object
`E = (R ⧸ x)^~` of `D(𝒪_U)` has the following properties.

* `E` is pseudo-coherent.
* `Ext^q_R(R ⧸ x, R) = 0` for `q ≥ 1`, computed on the periodic resolution, and
  `R𝓗om(E, 𝒪) ≅ E`.
* If `g : U' ⟶ U` is a map of affine objects whose map on global functions kills `x`, then
  `Lg^*E` is the associated complex of `R' ⊗_R (⋯ ⟶ R ⟶ R)`, whose differentials vanish, so
  `H^{-j}(Lg^*E) ≅ 𝒪_{U'}` for every `j ≥ 0`, and `R𝓗om(Lg^*E, 𝒪)` is represented by the complex
  with `𝒪_{U'}` in every degree `≥ 0` and zero differentials.

AxiomMath's module
`AlgebraicSpace.DerivedCategoriesOfSpaces.SheafHomBaseChangePseudoCoherentCounterexample`
treats `x = 1 + 1` (and `R = ℤ/4`); this file uses the parts of that module that are stated for a
general `x` (the periodic resolution `resolution`, the criterion `isZero_homology_sheafHom_iff`, the
structure sheaf `structureDerived`), and states for a general `x` the parts that are not.

## Main definitions

* `quotToSelf hx`: the injection `R ⧸ x ⟶ R` induced by multiplication by `x`.
* `quotientDerived U x`: the object `(R ⧸ x)^~` of `D(𝒪_U)`.
* `sheafHomQuotientDerived U x`: the object `R𝓗om((R ⧸ x)^~, 𝒪)`.
* `extendedResolutionComplex g₀ hx hker`: the complex `(R' ⊗_R P)^~` on `U'`, for `P` the
  periodic resolution of `R ⧸ x`.
* `homologyPullbackQuotientDerivedIso`: `H^{-j}(Lg^*(R ⧸ x)^~) ≅ 𝒪_{U'}` for `j ≥ 0`, when `g`
  kills `x`.
* `pullbackQuotientDerivedIso`: `Lg^*(R ⧸ x)^~ ≅ (R' ⊗_R P)^~`.

## Main results

* `subsingleton_ext_quot_self`: `Ext^q_R(R ⧸ x, R) = 0` for `q ≥ 1`.
* `exact_quotToSelf_smul_id`: `R ⧸ x` is the kernel of multiplication by `x` on `R`.
* `shortExact_quotToSelf_reduce`: the short exact sequence `0 ⟶ R ⧸ x ⟶ R ⟶ R ⧸ x ⟶ 0`.
* `isPseudoCoherent_quotientDerived`: `(R ⧸ x)^~` is pseudo-coherent.
* `exact_homology_sections_sheafHom_quotientDerived`: the exact sequence of the modules
  `H⁰(RΓ(R𝓗om(M^~, 𝒪)))` for `M = R ⧸ x`, `R`, `R ⧸ x`.
* `nonempty_sheafHom_quotientDerived_iso`: `R𝓗om((R ⧸ x)^~, 𝒪) ≅ (R ⧸ x)^~`.
* `nonempty_pullback_quotientDerived_iso`: when `g` kills `x`, `Lg^*(R ⧸ x)^~` is represented by the
  complex `⋯ ⟶ 𝒪 ⟶ 𝒪 ⟶ 0` with zero differentials.
* `nonempty_sheafHom_pullback_quotientDerived_iso`: when `g` kills `x`, `R𝓗om(Lg^*(R ⧸ x)^~, 𝒪)` is
  represented by the complex `0 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯` with zero differentials.
* `nonempty_homology_pullback_sheafHomQuotientDerived_iso`:
  `H^{-j}(Lg^*R𝓗om((R ⧸ x)^~, 𝒪)) ≅ 𝒪_{U'}` for `j ≥ 0`.

## Implementation notes

The annihilator hypothesis is stated as AxiomMath's module states it,
`∀ r, x * r = 0 → ∃ s, x * s = r`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0A8A.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard

/-- Extension of scalars along a ring map `ψ` with `ψ x = 0` kills multiplication by `x`.  This
generalizes AxiomMath's `extendScalars_map_two_smul_id_eq_zero` from `x = 1 + 1`. -/
theorem extendScalars_map_smul_id_eq_zero {R R' : Type u} [CommRing R] [CommRing R']
    (ψ : R →+* R') (x : R) (hψ : ψ x = 0) :
    (ModuleCat.extendScalars.{u, u, u} ψ).map (x • 𝟙 (ModuleCat.of R R)) = 0 := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} ψ
  refine (adj.homEquiv _ _).injective ?_
  rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_zero, Limits.comp_zero,
    adj.unit_naturality, Linear.smul_comp, Category.id_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  rw [ModuleCat.hom_smul, ModuleCat.hom_zero, LinearMap.smul_apply, LinearMap.zero_apply,
    ModuleCat.restrictScalars.smul_def, hψ]
  exact zero_smul R' _

section Ring

variable {R : Type u} [CommRing R] {x : R}

/-- A map `f : R ⟶ R` killed by precomposition with multiplication by `x` factors through
multiplication by `x`, when the annihilator of `x` is `x R`. -/
theorem exists_smul_id_comp_eq (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r)
    (f : ModuleCat.of R R ⟶ ModuleCat.of R R) (hf : (x • 𝟙 (ModuleCat.of R R)) ≫ f = 0) :
    ∃ g : ModuleCat.of R R ⟶ ModuleCat.of R R, (x • 𝟙 (ModuleCat.of R R)) ≫ g = f := by
  have h1 : x * f.hom (1 : R) = 0 := by
    have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hf) (1 : R)
    rwa [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
  obtain ⟨s, hs⟩ := hker _ h1
  refine ⟨s • 𝟙 (ModuleCat.of R R), ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  rw [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_one, ← hs, mul_comm]

/-- **`Ext^n_R(R ⧸ x, R) = 0` for `n ≥ 1`** when `x² = 0` and the annihilator of `x` is `x R`:
on the periodic resolution of `R ⧸ x` (Mathlib's `ProjectiveResolution.extMk_surjective` and
`ProjectiveResolution.extMk_eq_zero_iff`), a cocycle `R ⟶ R` of positive degree is killed by
precomposition with multiplication by `x`, so it factors through multiplication by `x`. -/
theorem subsingleton_ext_quot_self [HasExt.{w} (ModuleCat.{u} R)] (hx : x * x = 0)
    (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) (n : ℕ) :
    Subsingleton (Abelian.Ext.{w} (quot x) (ModuleCat.of R R) (n + 1)) := by
  suffices h : ∀ a : Abelian.Ext.{w} (quot x) (ModuleCat.of R R) (n + 1), a = 0 from
    ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro a
  obtain ⟨f, hf, rfl⟩ := (resolution x hx hker).extMk_surjective a (n + 2) rfl
  rw [(resolution x hx hker).extMk_eq_zero_iff f (n + 2) rfl hf n rfl]
  have hf' : (x • 𝟙 (ModuleCat.of R R)) ≫ (show ModuleCat.of R R ⟶ ModuleCat.of R R from f) = 0 :=
    (congrArg (· ≫ f) (periodic_d x hx (n + 1)).symm).trans hf
  obtain ⟨g, hg⟩ := exists_smul_id_comp_eq hker _ hf'
  exact ⟨g, (congrArg (· ≫ g) (periodic_d x hx n)).trans hg⟩

/-- The map `R ⧸ x ⟶ R` induced by multiplication by `x`, for `x² = 0`. -/
def quotToSelf (hx : x * x = 0) : quot x ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom ((Ideal.span {x}).liftQ (LinearMap.mulLeft R x) fun y hy ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_left_comm, hx, mul_zero])

/-- The composite `R ⟶ R ⧸ x ⟶ R` is multiplication by `x`. -/
@[reassoc]
theorem reduce_comp_quotToSelf (hx : x * x = 0) :
    reduce x ≫ quotToSelf hx = x • 𝟙 (ModuleCat.of R R) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  exact mul_one x

/-- The map `R ⧸ x ⟶ R` is injective when the annihilator of `x` is `x R`. -/
theorem mono_quotToSelf (hx : x * x = 0) (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) :
    Mono (quotToSelf hx) := by
  refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy ↦ ?_)
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨s, hs⟩ := hker r hy
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton'.2 ⟨s, by rw [mul_comm, hs]⟩)

/-- The quotient map `R ⟶ R ⧸ x` is surjective. -/
instance epi_reduce (x : R) : Epi (reduce x) :=
  (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- The composite `R ⧸ x ⟶ R ⟶ R ⧸ x` vanishes. -/
theorem quotToSelf_comp_reduce (hx : x * x = 0) : quotToSelf hx ≫ reduce x = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton'.2 ⟨r, mul_comm r x⟩)

/-- **The short exact sequence `0 ⟶ R ⧸ x ⟶ R ⟶ R ⧸ x ⟶ 0`**, for `x² = 0` with annihilator
`x R`: the first map is induced by multiplication by `x`, the second is the quotient map. -/
theorem shortExact_quotToSelf_reduce (hx : x * x = 0)
    (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) :
    (ShortComplex.mk (quotToSelf hx) (reduce x) (quotToSelf_comp_reduce hx)).ShortExact := by
  have := mono_quotToSelf hx hker
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2 fun r hr ↦ ?_)
    ‹_› (epi_reduce x)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 hr)
  exact ⟨Submodule.Quotient.mk a, by rw [← ha]; exact mul_comm x a⟩

/-- **`R ⧸ x` is the kernel of multiplication by `x` on `R`**, for `x² = 0` with annihilator `x R`:
the sequence `0 ⟶ R ⧸ x ⟶ R ⟶ R`, whose first map is induced by multiplication by `x`, is
exact. -/
theorem exact_quotToSelf_smul_id (hx : x * x = 0)
    (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) :
    (ShortComplex.mk (quotToSelf hx) (x • 𝟙 (ModuleCat.of R R)) (by
      rw [← reduce_comp_quotToSelf hx, ← Category.assoc, quotToSelf_comp_reduce,
        zero_comp])).Exact := by
  refine (ShortComplex.moduleCat_exact_iff _).2 fun r hr ↦ ?_
  obtain ⟨s, hs⟩ := hker r hr
  exact ⟨Submodule.Quotient.mk s, hs⟩

/-- Let `0 ⟶ H ⟶ M ⟶ H` be exact, with `M ≅ R` such that the composite `M ⟶ H ⟶ M` corresponds
to multiplication by `x`.  Then `H ≅ R ⧸ x`: both are the kernel of multiplication by `x`. -/
theorem nonempty_iso_quot_of_exact (hx : x * x = 0)
    (hker : ∀ r : R, x * r = 0 → ∃ s : R, x * s = r) {H M : ModuleCat.{u} R} {a : H ⟶ M}
    {b : M ⟶ H} (hab : a ≫ b = 0) (hex : (ShortComplex.mk a b hab).Exact) (ha : Mono a)
    (w : M ≅ ModuleCat.of R R) (hw : (b ≫ a) ≫ w.hom = w.hom ≫ (x • 𝟙 (ModuleCat.of R R))) :
    Nonempty (H ≅ quot x) := by
  have := mono_quotToSelf hx hker
  have hT := exact_quotToSelf_smul_id hx hker
  exact ⟨hex.isoOfMono hT w (a ≫ w.hom) ((Category.assoc _ _ _).symm.trans hw)⟩

end Ring

section Affine

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] (x : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))

/-- The object `(R ⧸ x)^~` of `D(𝒪_U)`, for `R` the ring of global functions of `U`.  For
`x = 1 + 1` it is AxiomMath's `quotDerived U`. -/
def quotientDerived :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U))) :=
  (affineDerivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj (quot x))

/-- The object `(R ⧸ x)^~` of `D(𝒪_U)` is the object associated with the `R`-module `R ⧸ x` placed
in degree `0`. -/
theorem quotientDerived_eq : quotientDerived U x =
    (affineDerivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj (quot x)) :=
  rfl

variable {x}

/-- `(R ⧸ x)^~` is pseudo-coherent when `x² = 0` and the annihilator of `x` is `x R`: `R ⧸ x`
has the periodic free resolution.  This generalizes AxiomMath's `isPseudoCoherent_quotDerived`
from `x = 1 + 1`. -/
theorem isPseudoCoherent_quotientDerived (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) :
    RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS (space U).1 (space U).2)
      (quotientDerived U x) := by
  refine (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).2 fun m ↦ ?_
  refine (isPseudoCoherentFrom_iff_representedAffineDerivedSections B S hS U _
    (qcohDerived_representedAffineDerivedAssociated_obj B S hS U _) m).2 ?_
  let res := resolution x hx hker
  have hPC : DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor _ 0).obj (quot x)) := by
    refine ⟨res.cochainComplex, ⟨⟨0, inferInstance⟩, fun i ↦ ?_⟩,
      ⟨RingTheory.TorIndependence.projectiveResolutionIsoSingle res⟩⟩
    by_cases hi : i ≤ 0
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hi
      have e : res.cochainComplex.X (-k) ≅ ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) := res.cochainComplexXIso (-k) k
      exact ⟨Module.Finite.equiv e.toLinearEquiv.symm, Module.Free.of_equiv e.toLinearEquiv.symm⟩
    · have : Subsingleton (res.cochainComplex.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (CochainComplex.isZero_of_isStrictlyLE _ 0 _ (by lia))
      exact ⟨inferInstance, inferInstance⟩
  exact ((DCAG.PseudoCoherence.pseudoCoherent_iff_all _).1 hPC m).ofIso
    (asIso ((representedAffineDerivedAdjunction B S hS U).unit.app _))

variable (x) in
/-- The object `R𝓗om((R ⧸ x)^~, 𝒪)` of `D(𝒪_U)`. -/
def sheafHomQuotientDerived :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U))) :=
  ((smallEtaleDerivedSheafHom B S hS (space U)).obj (op (quotientDerived U x))).obj
    (structureDerived (space U))

variable (x) in
/-- The object `sheafHomQuotientDerived U x` is the derived internal Hom from `(R ⧸ x)^~` to the
structure sheaf of `U`. -/
theorem sheafHomQuotientDerived_eq : sheafHomQuotientDerived U x =
    ((smallEtaleDerivedSheafHom B S hS (space U)).obj (op (quotientDerived U x))).obj
      (structureDerived (space U)) :=
  rfl

variable {U} in
/-- **`Ext^q((R ⧸ x)^~, 𝒪) = 0` for `q ≥ 1`** when `x² = 0` and the annihilator of `x` is `x R`:
maps `(R ⧸ x)^~ ⟶ 𝒪[q]` are elements of `Ext^q_R(R ⧸ x, R)`, which vanishes by
`subsingleton_ext_quot_self`. -/
theorem subsingleton_hom_quotientDerived_shift (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) (n : ℕ) :
    Subsingleton (quotientDerived U x ⟶ (structureDerived (space U))⟦((n + 1 : ℕ) : ℤ)⟧) := by
  let Φ := representedAffineDerivedAssociated B S hS U
  let R₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let e : (structureDerived (space U))⟦((n + 1 : ℕ) : ℤ)⟧ ≅
      Φ.obj (((DerivedCategory.singleFunctor _ 0).obj R₀)⟦((n + 1 : ℕ) : ℤ)⟧) :=
    (shiftFunctor _ _).mapIso (representedAffineDerivedAssociatedSingleUnitIso B S hS U 0).symm ≪≫
      ((Φ.commShiftIso ((n + 1 : ℕ) : ℤ)).app _).symm
  refine (((Iso.refl _).homCongr e).trans
    (representedAffineDerivedAssociatedFullyFaithful B S hS U).homEquiv.symm).subsingleton_congr.2
      ?_
  have := HasExt.standard (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
  exact (Abelian.Ext.homEquiv (X := quot x) (Y := R₀) (n := n + 1)).subsingleton_congr.1
    (subsingleton_ext_quot_self hx hker n)

variable {U} in
/-- **`R𝓗om((R ⧸ x)^~, 𝒪)` lies in `D^{≤ 0}`** when `x² = 0` and the annihilator of `x` is
`x R`: by AxiomMath's `isZero_homology_sheafHom_iff`, its `q`-th cohomology vanishes when
`Ext^q((R ⧸ x)^~, 𝒪)` does. -/
theorem isLE_sheafHom_quotientDerived (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) :
    (sheafHomQuotientDerived U x).IsLE 0 := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((n + 1 : ℕ) : ℤ) := ⟨i.toNat - 1, by lia⟩
  exact (isZero_homology_sheafHom_iff U _ (isPseudoCoherent_quotientDerived U hx hker) _).2
    (subsingleton_hom_quotientDerived_shift hx hker n)

/-- `(R ⧸ x)^~` lies in `D^{≤ 0}`. -/
instance isLE_quotientDerived : (quotientDerived U x).IsLE 0 :=
  isLE_affineDerivedAssociated_obj U _ 0

/-- `𝒪_U` lies in `D^{≥ 0}`. -/
instance isGE_structureDerived : (structureDerived (space U)).IsGE 0 :=
  inferInstanceAs ((DerivedCategory.Q.obj (structureComplex U)).IsGE 0)

/-- **`R𝓗om((R ⧸ x)^~, 𝒪)` lies in `D^{≥ 0}`**: AxiomMath's
`isGE_smallEtaleDerivedSheafHom_of_isLE_of_isGE`. -/
instance isGE_sheafHom_quotientDerived : (sheafHomQuotientDerived U x).IsGE 0 :=
  (sub_zero (0 : ℤ)) ▸ isGE_smallEtaleDerivedSheafHom_of_isLE_of_isGE B S hS (space U) _ _ 0 0
    inferInstance inferInstance

variable {U} in
/-- **`R𝓗om((R ⧸ x)^~, 𝒪)` has quasi-coherent cohomology** (Stacks 0A8A, AxiomMath's
`qcohDerived_smallEtaleDerivedSheafHom_of_isPseudoCoherent`). -/
theorem qcohDerived_sheafHom_quotientDerived (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) :
    QcohDerived B S hS (space U) (sheafHomQuotientDerived U x) :=
  qcohDerived_smallEtaleDerivedSheafHom_of_isPseudoCoherent (space U) _ _
    (isPseudoCoherent_quotientDerived U hx hker) (derivedCategoryBPlus_structureDerived U)

/-- The ring `R` of global functions of `U`, as a module over itself.  An abbreviation, so that
the statements about `ModuleCat.of` apply to it. -/
abbrev selfModule : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)

/-- **`RΓ(R𝓗om(R^~, 𝒪)) ≅ R` in `D(R)`, compatibly with the endomorphisms of `R`**: under this
isomorphism the endomorphism induced by `h : R ⟶ R` in the contravariant variable corresponds to
`h`. -/
theorem exists_iso_sections_sheafHom_associated_self :
    ∃ w : (affineDerivedDualSections U).obj (op ((affineDerivedAssociated U).obj
          ((DerivedCategory.singleFunctor _ 0).obj (selfModule U)))) ≅
        (DerivedCategory.singleFunctor _ 0).obj (selfModule U),
      ∀ h : selfModule U ⟶ selfModule U,
        (affineDerivedDualSections U).map ((affineDerivedAssociated U).map
          ((DerivedCategory.singleFunctor _ 0).map h)).op ≫ w.hom =
          w.hom ≫ (DerivedCategory.singleFunctor _ 0).map h := by
  obtain ⟨v, hv⟩ := exists_iso_sheafHom_structureDerived (space U)
    (affineDerivedAssociatedSingleUnitIso U)
  refine ⟨(affineDerivedSections U).mapIso v ≪≫ (asIso ((affineDerivedAdjunction U).unit.app
    ((DerivedCategory.singleFunctor _ 0).obj (selfModule U)))).symm, fun h ↦ ?_⟩
  have h1 : (DerivedCategory.singleFunctor _ 0).map h ≫ (affineDerivedAdjunction U).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj (selfModule U)) =
      (affineDerivedAdjunction U).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj (selfModule U)) ≫
        (affineDerivedSections U).map
          ((affineDerivedAssociated U).map ((DerivedCategory.singleFunctor _ 0).map h)) :=
    (affineDerivedAdjunction U).unit.naturality _
  have e1 := congrArg (affineDerivedSections U).map (hv ((affineDerivedAssociated U).map
    ((DerivedCategory.singleFunctor _ 0).map h)))
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 : (affineDerivedSections U).map ((affineDerivedAssociated U).map
        ((DerivedCategory.singleFunctor _ 0).map h)) ≫
        inv ((affineDerivedAdjunction U).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj (selfModule U))) =
      inv ((affineDerivedAdjunction U).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj (selfModule U))) ≫
        (DerivedCategory.singleFunctor _ 0).map h := by
    rw [IsIso.comp_inv_eq, Category.assoc, h1, IsIso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans ?_)
  rw [Category.assoc, e2, Category.assoc]

/-- **`H⁰(RΓ(R𝓗om(R^~, 𝒪))) ≅ R`, compatibly with the endomorphisms of `R`**: under this
isomorphism the endomorphism induced by `h : R ⟶ R` in the contravariant variable corresponds to
`h`. -/
theorem exists_iso_homology_sections_sheafHom_associated_self :
    ∃ w : (DerivedCategory.homologyFunctor _ 0).obj ((affineDerivedSections U).obj
          (((smallEtaleDerivedSheafHom B S hS (space U)).obj
            (op ((affineDerivedAssociated U).obj ((DerivedCategory.singleFunctor _ 0).obj
              (selfModule U))))).obj (structureDerived (space U)))) ≅ selfModule U,
      ∀ h : selfModule U ⟶ selfModule U,
        (DerivedCategory.homologyFunctor _ 0).map ((affineDerivedSections U).map
          (((smallEtaleDerivedSheafHom B S hS (space U)).map
            ((affineDerivedAssociated U).map ((DerivedCategory.singleFunctor _ 0).map h)).op).app
              (structureDerived (space U)))) ≫ w.hom = w.hom ≫ h := by
  obtain ⟨v, hv⟩ := exists_iso_sections_sheafHom_associated_self U
  refine ⟨(DerivedCategory.homologyFunctor _ 0).mapIso v ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (selfModule U), fun h ↦ ?_⟩
  have h2 : (DerivedCategory.homologyFunctor _ 0).map ((DerivedCategory.singleFunctor _ 0).map h) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app (selfModule U) =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app (selfModule U) ≫ h :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.naturality h
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm).trans ?_
  refine (congrArg (fun t ↦ (DerivedCategory.homologyFunctor _ 0).map t ≫ _) (hv h)).trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm

variable {U} in
/-- **The sequence `0 ⟶ H⁰(RΓ(R𝓗om((R ⧸ x)^~, 𝒪))) ⟶ H⁰(RΓ(R𝓗om(R^~, 𝒪))) ⟶
H⁰(RΓ(R𝓗om((R ⧸ x)^~, 𝒪)))` is exact** when `x² = 0` and the annihilator of `x` is `x R`.  It
is the beginning of the long exact sequence of `0 ⟶ R ⧸ x ⟶ R ⟶ R ⧸ x ⟶ 0`; the first map is
injective because `RΓ(R𝓗om((R ⧸ x)^~, 𝒪))` lies in `D^{≥ 0}`. -/
theorem exact_homology_sections_sheafHom_quotientDerived (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) :
    ∃ h : (DerivedCategory.homologyFunctor _ 0).map ((affineDerivedDualSections U).map
          ((affineDerivedAssociated U).map ((DerivedCategory.singleFunctor _ 0).map
            (reduce x))).op) ≫
        (DerivedCategory.homologyFunctor _ 0).map ((affineDerivedDualSections U).map
          ((affineDerivedAssociated U).map ((DerivedCategory.singleFunctor _ 0).map
            (quotToSelf hx))).op) = 0,
      (ShortComplex.mk _ _ h).Exact ∧
        Mono ((DerivedCategory.homologyFunctor _ 0).map ((affineDerivedDualSections U).map
          ((affineDerivedAssociated U).map ((DerivedCategory.singleFunctor _ 0).map
            (reduce x))).op)) := by
  have hT := (affineDerivedAssociated U).map_distinguished _
    (shortExact_quotToSelf_reduce hx hker).singleTriangle_distinguished
  obtain ⟨δ, hδ⟩ := exists_distinguished_smallEtaleDerivedSheafHom B S hS (space U)
    (structureDerived (space U)) _ hT
  have hT' := (affineDerivedSections U).map_distinguished _ hδ
  have := isGE_affineDerivedSections_obj U (sheafHomQuotientDerived U x) 0
  exact ⟨_, DerivedCategory.HomologySequence.exact₂ _ hT' 0,
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT' (-1) 0).2
      ((DerivedCategory.isZero_of_isGE ((affineDerivedSections U).obj
        (sheafHomQuotientDerived U x)) 0 (-1) (by lia)).eq_of_src _ _)⟩

variable {U} in
/-- **`H⁰(RΓ(R𝓗om((R ⧸ x)^~, 𝒪))) ≅ R ⧸ x`** when `x² = 0` and the annihilator of `x` is `x R`.
The left-hand side is the kernel of multiplication by `x` on `R`, the first differential of the
complex `R ⟶ R ⟶ R ⟶ ⋯` obtained by applying `Hom_R(-, R)` to the periodic resolution, and this
kernel is `R ⧸ x` (`exact_quotToSelf_smul_id`). -/
theorem nonempty_homology_sections_sheafHom_quotientDerived_iso (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj ((affineDerivedSections U).obj
      (sheafHomQuotientDerived U x)) ≅ quot x) := by
  obtain ⟨h, hex, hmono⟩ := exact_homology_sections_sheafHom_quotientDerived hx hker
  obtain ⟨w, hw⟩ := exists_iso_homology_sections_sheafHom_associated_self U
  -- `M ↦ H⁰(RΓ(R𝓗om(M^~, 𝒪)))` as a contravariant functor
  have hfac := (((DerivedCategory.singleFunctor _ 0 ⋙ affineDerivedAssociated U).op ⋙
    affineDerivedDualSections U ⋙ DerivedCategory.homologyFunctor _ 0).map_comp
      (quotToSelf hx).op (reduce x).op).symm
  rw [← op_comp, reduce_comp_quotToSelf] at hfac
  exact nonempty_iso_quot_of_exact hx hker h hex hmono w
    ((congrArg (· ≫ w.hom) hfac).trans (hw _))

variable {U} in
/-- **`R𝓗om((R ⧸ x)^~, 𝒪) ≅ (R ⧸ x)^~`** when `x² = 0` and the annihilator of `x` is `x R`: the
left-hand side lies in `D_QCoh`, in `D^{≥ 0}` and in `D^{≤ 0}`, so it is `M^~` for the `R`-module
`M = H⁰(RΓ(R𝓗om((R ⧸ x)^~, 𝒪)))`, which is `R ⧸ x` by
`nonempty_homology_sections_sheafHom_quotientDerived_iso`. -/
theorem nonempty_sheafHom_quotientDerived_iso (hx : x * x = 0)
    (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r) :
    Nonempty (sheafHomQuotientDerived U x ≅ quotientDerived U x) := by
  obtain ⟨e⟩ := nonempty_homology_sections_sheafHom_quotientDerived_iso hx hker
  have hK := qcohDerived_sheafHom_quotientDerived hx hker
  have := isIso_affineDerivedAdjunction_counit_app U _ hK
  have := isLE_sheafHom_quotientDerived hx hker
  have := isGE_affineDerivedSections_obj U (sheafHomQuotientDerived U x) 0
  have := isLE_affineDerivedSections_obj U _ hK 0
  obtain ⟨A, ⟨eA⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((affineDerivedSections U).obj (sheafHomQuotientDerived U x)) 0
  exact ⟨(asIso ((affineDerivedAdjunction U).counit.app (sheafHomQuotientDerived U x))).symm ≪≫
    (affineDerivedAssociated U).mapIso (eA ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A).symm ≪≫
        (DerivedCategory.homologyFunctor _ 0).mapIso eA.symm ≪≫ e))⟩

end Affine

section Pullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U U' : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  (g₀ : U' ⟶ U) {x : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)} (hx : x * x = 0)
  (hker : ∀ r : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤), x * r = 0 → ∃ s, x * s = r)

/-- The complex `(R' ⊗_R P)^~` on `U'`, for `P` the periodic resolution of `R ⧸ x`.  For
`x = 1 + 1` it is AxiomMath's `reducedComplex`. -/
def extendedResolutionComplex :
    CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U'))) ℤ :=
  ((representedAffineAssociated B S hS U').mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((ModuleCat.extendScalars.{u, u, u}
        (representedAffineCommRingCatHom B S hS g₀).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (resolution x hx hker).cochainComplex)

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- Let `x² = 0`, and let the annihilator of `x` in `R` be generated by `x`. The complex
`(R' ⊗_R P)^~` on `U'` is obtained from the periodic resolution `P` of `R ⧸ x` by extending the
scalars from `R` to `R'` and passing to the associated modules in each degree. -/
theorem extendedResolutionComplex_eq : extendedResolutionComplex g₀ hx hker =
    ((representedAffineAssociated B S hS U').mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((ModuleCat.extendScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS g₀).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (resolution x hx hker).cochainComplex) :=
  rfl

/-- **`Lg^*(R ⧸ x)^~ ≅ (R' ⊗_R P)^~`**: `(R ⧸ x)^~ ≅ P^~` with `P^~` a bounded above complex of
flat modules, on which `Lg^*` is the degreewise pullback, and `g^*(M^~) ≅ (R' ⊗_R M)^~`.  This
generalizes AxiomMath's `pullbackQuotDerivedIso` from `x = 1 + 1`. -/
def pullbackQuotientDerivedIso :
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).obj
        (quotientDerived U x) ≅
      DerivedCategory.Q.obj (extendedResolutionComplex g₀ hx hker) := by
  let res := resolution x hx hker
  let A := representedAffineAssociated B S hS U
  let K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U))) ℤ :=
    (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj res.cochainComplex
  have : CochainComplex.IsStrictlyLE K 0 := (CochainComplex.isStrictlyLE_iff K 0).2 fun i hi ↦
    A.map_isZero (CochainComplex.isZero_of_isStrictlyLE _ 0 i hi)
  have hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS (space U)).O) (K.X i) := by
    intro i
    by_cases hi : i ≤ 0
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hi
      exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _
        (A.mapIso (res.cochainComplexXIso (-k) k) ≪≫
          representedAffineAssociatedObjUnitIso B S hS U).symm
        (DCAG.SheafOfModules.DerivedTensorProduct.isFlat_unit
          (Y := smallEtaleRingedSite B S hS _ (isAlgebraicSpace_yoneda B S hS U)))
    · exact isFlat_of_isZero B S hS
        (A.map_isZero (CochainComplex.isZero_of_isStrictlyLE _ 0 i (by lia)))
  exact (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).mapIso
      ((representedAffineDerivedAssociated B S hS U).mapIso
          (RingTheory.TorIndependence.projectiveResolutionIsoSingle res).symm ≪≫
        A.mapDerivedCategoryFactors.app res.cochainComplex) ≪≫
    smallEtaleDerivedModulePullbackObjQIso (representedSpaceMap B S hS g₀) K 0 hflat ≪≫
    DerivedCategory.Q.mapIso
      ((representedAffineComplexPullbackIso B S hS g₀).app res.cochainComplex)

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
variable {g₀ hx hker} in
/-- The differentials of `(R' ⊗_R P)^~` vanish when `x` maps to `0` in `R'`.  This generalizes
AxiomMath's `reducedComplex_d_eq_zero` from `x = 1 + 1`. -/
theorem extendedResolutionComplex_d_eq_zero
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0)
    (n₁ n₂ : ℤ) (k : ℕ) (h₁ : -((k + 1 : ℕ) : ℤ) = n₁) (h₂ : -(k : ℤ) = n₂) :
    (extendedResolutionComplex g₀ hx hker).d n₁ n₂ = 0 := by
  let res := resolution x hx hker
  change (representedAffineAssociated B S hS U').map
    ((ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g₀).hom).map
      (res.cochainComplex.d n₁ n₂)) = 0
  have hd : (ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g₀).hom).map
      (res.complex.d (k + 1) k) = 0 := by
    change (ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g₀).hom).map
      ((periodic x hx).d (k + 1) k) = 0
    rw [periodic_d]
    exact extendScalars_map_smul_id_eq_zero _ x hψ
  rw [ProjectiveResolution.cochainComplex_d res n₁ n₂ (k + 1) k h₁ h₂]
  simp only [Functor.map_comp, hd, zero_comp, comp_zero, Functor.map_zero]

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
variable {g₀ hx hker} in
/-- Every differential of `(R' ⊗_R P)^~` vanishes when `x` maps to `0` in `R'`. -/
theorem extendedResolutionComplex_d
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0) (i j : ℤ) :
    (extendedResolutionComplex g₀ hx hker).d i j = 0 := by
  by_cases hij : i + 1 = j
  · by_cases hj : j ≤ 0
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hj
      exact extendedResolutionComplex_d_eq_zero hψ i (-k) k (by push_cast; lia) rfl
    · exact ((representedAffineAssociated B S hS U').map_isZero
        ((ModuleCat.extendScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS g₀).hom).map_isZero
            (CochainComplex.isZero_of_isStrictlyLE _ 0 j (by lia)))).eq_of_tgt _ _
  · exact HomologicalComplex.shape _ _ _ hij

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- `(R' ⊗_R P)^~` is zero in positive degrees. -/
theorem isZero_extendedResolutionComplex_X {n : ℤ} (hn : 0 < n) :
    IsZero ((extendedResolutionComplex g₀ hx hker).X n) :=
  (representedAffineAssociated B S hS U').map_isZero
    ((ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g₀).hom).map_isZero
      (CochainComplex.isZero_of_isStrictlyLE _ 0 n hn))

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- The term of `(R' ⊗_R P)^~` in degree `-j ≤ 0` is `𝒪_{U'}`. -/
def extendedResolutionComplexXIso (j : ℕ) :
    (extendedResolutionComplex g₀ hx hker).X (-(j : ℤ)) ≅
      SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U')) :=
  (representedAffineAssociated B S hS U').mapIso
      ((ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g₀).hom).mapIso
        ((resolution x hx hker).cochainComplexXIso (-(j : ℤ)) j) ≪≫
          ModuleCat.ExtendScalars.objSelfIso _) ≪≫
    representedAffineAssociatedObjUnitIso B S hS U'

variable {g₀} in
include hx hker in
/-- **`Lg^*(R ⧸ x)^~` is represented by the complex `⋯ ⟶ 𝒪 ⟶ 𝒪 ⟶ 0`** with a copy of `𝒪_{U'}` in
every degree `≤ 0` and zero differentials, when `g` kills `x`: it is represented by the complex
`(R' ⊗_R P)^~` of the periodic resolution `P`. -/
theorem nonempty_pullback_quotientDerived_iso
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0) :
    Nonempty ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).obj
        (quotientDerived U x) ≅
      DerivedCategory.Q.obj (CochainComplex.nonposConst
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U'))))) := by
  have h (n : ℤ) (hn : n ≤ 0) : Nonempty ((extendedResolutionComplex g₀ hx hker).X n ≅
      SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U'))) := by
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hn
    exact ⟨extendedResolutionComplexXIso g₀ hx hker j⟩
  exact ⟨pullbackQuotientDerivedIso g₀ hx hker ≪≫ DerivedCategory.Q.mapIso
    (CochainComplex.isoNonposConst (extendedResolutionComplex_d hψ) _ (fun n hn ↦ (h n hn).some)
      fun _ hn ↦ isZero_extendedResolutionComplex_X g₀ hx hker hn)⟩

variable {g₀} in
/-- **`H^{-j}(Lg^*(R ⧸ x)^~) ≅ 𝒪_{U'}` for `j ≥ 0`**, when `g` kills `x`: `Lg^*(R ⧸ x)^~` is
represented by the complex `(R' ⊗_R P)^~`, which has `𝒪_{U'}` in every nonpositive degree and
zero differentials. -/
def homologyPullbackQuotientDerivedIso
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0) (j : ℕ) :
    (DerivedCategory.homologyFunctor _ (-(j : ℤ))).obj
        ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).obj
          (quotientDerived U x)) ≅
      SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U')) :=
  (DerivedCategory.homologyFunctor _ _).mapIso (pullbackQuotientDerivedIso g₀ hx hker) ≪≫
    (DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (space U'))) (-(j : ℤ))).app
        (extendedResolutionComplex g₀ hx hker) ≪≫
    (ShortComplex.HomologyData.ofZeros ((extendedResolutionComplex g₀ hx hker).sc (-(j : ℤ)))
      (extendedResolutionComplex_d hψ _ _)
      (extendedResolutionComplex_d hψ _ _)).left.homologyIso ≪≫
    extendedResolutionComplexXIso g₀ hx hker j

variable {g₀} in
include hx hker in
/-- **`R𝓗om(Lg^*(R ⧸ x)^~, 𝒪)` is represented by the complex `0 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯`** with a copy of
`𝒪_{U'}` in every degree `≥ 0` and zero differentials, when `g` kills `x`: `Lg^*(R ⧸ x)^~` is
represented by `(R' ⊗_R P)^~`, which has `𝒪_{U'}` in every degree `≤ 0` and zero differentials. -/
theorem nonempty_sheafHom_pullback_quotientDerived_iso
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0) :
    Nonempty (((smallEtaleDerivedSheafHom B S hS (space U')).obj
        (op ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).obj
          (quotientDerived U x)))).obj (structureDerived (space U')) ≅
      DerivedCategory.Q.obj (CochainComplex.nonnegConst
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U'))))) := by
  let e := pullbackQuotientDerivedIso g₀ hx hker ≪≫ DerivedCategory.Q.mapIso
    (CochainComplex.isoOfDEqZero (extendedResolutionComplex_d hψ)
      (CochainComplex.zeroDifferentialComplex_d (extendedResolutionComplex g₀ hx hker).X)
      fun _ ↦ Iso.refl _)
  obtain ⟨K, hK, ⟨eK⟩⟩ := isPseudoCoherent_smallEtaleDerivedModulePullback
    (representedSpaceMap B S hS g₀) _ (isPseudoCoherent_quotientDerived U hx hker)
  let a := ((smallEtaleDerivedSheafHom B S hS (space U')).mapIso e.symm.op).app
    (structureDerived (space U'))
  obtain ⟨b⟩ := nonempty_sheafHom_zeroDifferentialComplex_iso
    (extendedResolutionComplex g₀ hx hker).X
    (fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hn
      exact ⟨extendedResolutionComplexXIso g₀ hx hker j⟩)
    (fun n hn ↦ isZero_extendedResolutionComplex_X g₀ hx hker hn)
    (qcohDerived_smallEtaleDerivedSheafHom_of_isPseudoCoherent (space U') _ _
      ⟨K, hK, ⟨@Iso.trans (DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS (space U')))) _ _ _ _ eK e⟩⟩
      (derivedCategoryBPlus_structureDerived U'))
  exact ⟨a ≪≫ b⟩

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- The structure sheaf of `U'` is not zero when `R' ≠ 0`. -/
theorem not_isZero_unit [Nontrivial Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)] :
    ¬ IsZero (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U'))) := by
  intro hO
  have := (representedAffineAssociatedFullyFaithful B S hS U').faithful
  have hR := isZero_of_faithful (representedAffineAssociated B S hS U')
    (hO.of_iso (representedAffineAssociatedObjUnitIso B S hS U'))
  exact not_subsingleton _ (ModuleCat.isZero_iff_subsingleton.1 hR)

variable {g₀} in
include hx hker in
/-- **`H^{-j}(Lg^*R𝓗om((R ⧸ x)^~, 𝒪)) ≅ 𝒪_{U'}` for `j ≥ 0`**, when `x² = 0`, the annihilator
of `x` is `x R` and `g` kills `x`: `R𝓗om((R ⧸ x)^~, 𝒪) ≅ (R ⧸ x)^~` by
`nonempty_sheafHom_quotientDerived_iso`, and `H^{-j}(Lg^*(R ⧸ x)^~) ≅ 𝒪_{U'}` by
`homologyPullbackQuotientDerivedIso`. -/
theorem nonempty_homology_pullback_sheafHomQuotientDerived_iso
    (hψ : (representedAffineCommRingCatHom B S hS g₀).hom x = 0) (j : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor _ (-(j : ℤ))).obj
        ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).obj
          (sheafHomQuotientDerived U x)) ≅
      SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (space U'))) := by
  obtain ⟨e⟩ := nonempty_sheafHom_quotientDerived_iso hx hker
  exact ⟨(DerivedCategory.homologyFunctor _ _).mapIso
    ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀)).mapIso e) ≪≫
      homologyPullbackQuotientDerivedIso hx hker hψ j⟩

end Pullback

end AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample
