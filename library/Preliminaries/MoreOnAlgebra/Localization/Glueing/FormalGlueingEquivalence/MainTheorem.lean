/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/MainTheorem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
import all Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
import all Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse

/-!
# Formal glueing of module categories: the formal glueing theorem and descent

This file completes the proof of the formal glueing theorem: for a flat map `R → S` inducing an
isomorphism `R / I ≅ S / IS`, the generic component of the counit of compatible sections is
surjective, so the canonical functor `Can` and the functor `H⁰` of compatible sections are
quasi-inverse equivalences of categories.

It also proves descent: an `S`-linear map to or from a module obtained by extension of scalars
descends to an `R`-linear map when its kernel and cokernel are `I`-power torsion, its kernel and
cokernel descending as well. Finally it registers Stacks 05EV.

## Main results

* `FormalGlueing.canonicalFunctor_sections_areQuasiInverse`: the formal glueing theorem — `Can`
  and `H⁰` are the forward and inverse functors of an equivalence.
* `TopCat.Sheaf.sheafEquivGlueData` (registered here for Stacks 05EV): sheaves on a space are
  identified with glueing data on an open cover.

## Implementation notes

For descent, extension and restriction of scalars are the canonical functors on `ModuleCat`, so
the source's tensor product is represented canonically and all compatibility statements are
equalities of module morphisms; the kernel and cokernel isomorphisms are stated after restriction
of scalars from `S` to `R`.

## References

* [Stacks Project, Tag 05ER](https://stacks.math.columbia.edu/tag/05ER)
* [Stacks Project, Tag 0ALK](https://stacks.math.columbia.edu/tag/0ALK)
* [Stacks Project, Tag 05EV](https://stacks.math.columbia.edu/tag/05EV)
-/

section

@[expose] public section

open CategoryTheory FormalGlueing TensorProduct

namespace FormalGlueing

universe u v w

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R)

attribute [local instance] FormalGlueing.restrictScalars_isScalarTower

private theorem smul_injective_of_isUnit {M : Type*} [AddCommGroup M] [Module R M] (a : R)
    (ha : IsUnit (algebraMap R (Module.End R M) a)) :
    Function.Injective (fun y : M ↦ a • y) :=
  ((Module.End.isUnit_iff _).mp ha).1

private theorem tensor_smul_injective_of_isUnit {M : Type*} [AddCommGroup M] [Module R M]
    (a : R) (ha : IsUnit (algebraMap R (Module.End R M) a)) :
    Function.Injective (fun y : S ⊗[R] M ↦ a • y) := by
  let e := LinearEquiv.ofBijective (algebraMap R (Module.End R M) a)
    ((Module.End.isUnit_iff _).mp ha)
  have he : ∀ y : S ⊗[R] M, LinearEquiv.lTensor S e y = a • y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul s m => simp [e, TensorProduct.tmul_smul]
    | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  intro y z hyz
  apply (LinearEquiv.lTensor S e).injective
  simpa only [he] using hyz

private noncomputable def awayInvPowSMul (i : Fin r) (n : ℕ)
    (N : ModuleCat.{w} (Localization.Away (f i))) (y : restrictFromAway f i N) :
    restrictFromAway f i N :=
  (show N from
    (IsLocalization.Away.invSelf (f i) ^ n : Localization.Away (f i)) • (show N from y))

private theorem pow_smul_awayInvPowSMul (i : Fin r) (n : ℕ)
    (N : ModuleCat.{w} (Localization.Away (f i))) (y : restrictFromAway f i N) :
    (f i) ^ n • awayInvPowSMul f i n N y = y := by
  change (algebraMap R (Localization.Away (f i)) ((f i) ^ n)) •
    ((IsLocalization.Away.invSelf (f i) ^ n : Localization.Away (f i)) • (show N from y)) = y
  rw [smul_smul, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_smul]

-- Elaborating the scalar restrictions of glueing data needs a larger budget.
private theorem mem_range_genericCounit_of_pow_smul
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (x : restrictFromTarget (R := R) S X.generic) (n : ℕ)
    (h : Fin r → FormalGlueing.sections S f X)
    (hh : ∀ i, (f i) ^ n • x = (h i).1.1)
    (hc : ∀ i j, (f j) ^ n • h i = (f i) ^ n • h j) :
    x ∈ LinearMap.range (FormalGlueing.sectionsGenericCounit S f X) := by
  let m : ∀ i, restrictFromAway f i (X.localPiece i) := fun i ↦
    awayInvPowSMul.{u, max u v w} f i n (X.localPiece i) ((h i).1.2 i)
  have hm : ∀ i, (f i) ^ n • m i = (h i).1.2 i := fun i ↦
    pow_smul_awayInvPowSMul.{u, max u v w} f i n (X.localPiece i) ((h i).1.2 i)
  have h1 : ∀ i, X.alpha i
      (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) _ x) =
        (TensorProduct.mk R S _) 1 (m i) := by
    intro i
    apply tensor_smul_injective_of_isUnit S ((f i) ^ n)
      (FormalGlueing.localPiece_map_units S f X i ⟨(f i) ^ n, n, rfl⟩)
    dsimp only
    have := (h i).2.1 i
    rw [← hh i] at this
    change X.alpha i (LocalizedModule.mkLinearMap _ _
      ((algebraMap R S (f i ^ n)) • (show X.generic from x))) = _ at this
    rw [map_smul, map_smul, algebraMap_smul] at this
    rw [this, TensorProduct.mk_apply, TensorProduct.mk_apply, ← TensorProduct.tmul_smul, hm]
  have hloc : ∀ i j, (h i).1.2 j = (f i) ^ n • m j := by
    intro i j
    apply smul_injective_of_isUnit ((f j) ^ n)
      (FormalGlueing.localPiece_map_units S f X j ⟨(f j) ^ n, n, rfl⟩)
    have := congrArg (fun y : FormalGlueing.sections S f X ↦ y.1.2 j) (hc i j)
    dsimp only at this ⊢
    change (f j) ^ n • (h i).1.2 j = (f i) ^ n • (h j).1.2 j at this
    rw [this, ← hm j, smul_comm]
  have h2 : ∀ i j, X.alphaIJ i j
      (LocalizedModule.mkLinearMap (Cech.cechSub f {j}) _ (m i)) =
        LocalizedModule.mkLinearMap (Cech.cechSub f {i}) _ (m j) := by
    intro i j
    have := FormalGlueing.singletonLocalization_isLocalized f
      (restrictFromAway f j (X.localPiece j)) i
    apply smul_injective_of_isUnit ((f i) ^ n)
      (IsLocalizedModule.map_units (S := Submonoid.powers (f i))
        (LocalizedModule.mkLinearMap (Cech.cechSub f {i})
          (restrictFromAway f j (X.localPiece j))) ⟨(f i) ^ n, n, rfl⟩)
    dsimp only
    rw [← map_smul, ← map_smul, ← map_smul, hm, ← hloc]
    exact (h i).2.2 i j
  let t : FormalGlueing.sections S f X := ⟨(x, m), h1, h2⟩
  refine ⟨(1 : S) ⊗ₜ[R] t, ?_⟩
  rw [FormalGlueing.sectionsGenericCounit_tmul, one_smul]

/-- The generic counit, with target the underlying module over both `R` and `S`. -/
private noncomputable abbrev genericCounit
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) :
    S ⊗[R] FormalGlueing.sections S f X →ₗ[S] restrictFromTarget (R := R) S X.generic :=
  FormalGlueing.sectionsGenericCounit S f X

private theorem exists_pow_smul_mem_range_genericCounit
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (x : restrictFromTarget (R := R) S X.generic) :
    ∃ n : ℕ, ∀ i, (f i) ^ n • x ∈
      (LinearMap.range (genericCounit S f X)).restrictScalars R := by
  choose n hn using fun i ↦ genericCounit_pow_smul_mem_range S f X i x
  refine ⟨∑ i, n i, fun i ↦ ?_⟩
  have hle : n i ≤ ∑ j, n j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
  apply Submodule.smul_mem
  change algebraMap R S (f i ^ n i) • (show X.generic from x) ∈
    LinearMap.range (genericCounit S f X)
  rw [map_pow]
  exact hn i

private theorem torsion_of_generator_powers {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ} (a : Fin n → A)
    (h : ∀ x : M, ∀ i, ∃ k : ℕ, a i ^ k • x = 0) :
    IsIPowerTorsion A M (Ideal.span (Set.range a)) := by
  intro x
  let J : Ideal A := (LinearMap.toSpanSingleton A M x).ker
  have hJ : Ideal.span (Set.range a) ≤ J.radical := by
    apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    exact h x i
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ
    (Submodule.fg_span (Set.finite_range a))
  exact ⟨k + 1, Nat.succ_pos _, fun b hb ↦ hk (Ideal.pow_le_pow_right (Nat.le_succ k) hb)⟩

-- Elaborating the scalar restrictions of glueing data needs a larger budget.
private theorem genericCounit_surjective (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map))
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) :
    Function.Surjective (genericCounit S f X) := by
  let H := FormalGlueing.sections S f X
  let E' := restrictFromTarget (R := R) S X.generic
  let Ψ : S ⊗[R] H →ₗ[S] E' := genericCounit S f X
  let Q := E' ⧸ LinearMap.range Ψ
  have hQ : IsIPowerTorsion R Q (Ideal.span (Set.range f)) := by
    apply torsion_of_generator_powers f
    intro q i
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨n, hn⟩ := exists_pow_smul_mem_range_genericCounit S f X x
      refine ⟨n, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hn i
  have hflip :=
    ((IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective.{u, v,
    max u v w} R S (Ideal.span (Set.range f)) hflat).2 hq) Q hQ
  let μ : S ⊗[R] Q →ₗ[S] Q := LinearMap.liftBaseChange S LinearMap.id
  have hμ1 : ∀ q : Q, μ ((1 : S) ⊗ₜ[R] q) = q := fun q ↦ by
    simp [μ, LinearMap.liftBaseChange_tmul]
  have hone : Function.Bijective (fun q : Q ↦ (1 : S) ⊗ₜ[R] q) := by
    have : (fun q : Q ↦ (1 : S) ⊗ₜ[R] q) =
        TensorProduct.comm R Q S ∘ (TensorProduct.mk R Q S).flip 1 := by
      funext q; simp
    rw [this]
    exact (TensorProduct.comm R Q S).bijective.comp hflip
  have hμ : Function.Bijective μ := by
    refine ⟨fun y z hyz ↦ ?_, fun q ↦ ⟨_, hμ1 q⟩⟩
    obtain ⟨y, rfl⟩ := hone.2 y
    obtain ⟨z, rfl⟩ := hone.2 z
    simp only [hμ1] at hyz
    rw [hyz]
  let eμ := LinearEquiv.ofBijective μ hμ
  let P : E' →ₗ[S] S ⊗[R] Q := eμ.symm.toLinearMap.comp (LinearMap.range Ψ).mkQ
  have hP : ∀ x : E', P x = (1 : S) ⊗ₜ[R] (LinearMap.range Ψ).mkQ x := by
    intro x
    apply eμ.injective
    simp [P, eμ, hμ1]
    rfl
  have hPsurj : Function.Surjective P :=
    eμ.symm.surjective.comp (LinearMap.range Ψ).mkQ_surjective
  have hexact : Function.Exact Ψ P := by
    intro x
    simp only [P, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Set.mem_range]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨E, _, _, a, b, c, ha, hab, hb, hca, hbc⟩ :=
    FormalGlueing.exists_shortExactSequence_lift_of_flat_baseChange.{u, v, max u v w, max u v w,
      max u v w} R S (Ideal.span (Set.range f)) (Submodule.fg_span (Set.finite_range f))
      hflat hq Q H hQ E' Ψ P (genericCounit_injective S f hflat hq X) hPsurj hexact
  have hc : ∀ e : E, c e ∈ LinearMap.range Ψ := by
    intro e
    obtain ⟨n, -, hn⟩ := hQ (b e)
    have hker : ∀ i, ∃ h : H, a h = (f i) ^ n • e := by
      intro i
      refine (hab _).1 ?_
      rw [map_smul]
      exact hn _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n)
    choose h hh using hker
    have hca' : ∀ y : H, c (a y) = (y : _).1.1 := by
      intro y
      have := LinearMap.congr_fun hca y
      simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
        LinearMap.restrictScalars_apply] at this
      rw [this]
      change FormalGlueing.sectionsGenericCounit S f X ((1 : S) ⊗ₜ[R] y) = _
      rw [FormalGlueing.sectionsGenericCounit_tmul, one_smul]
    apply mem_range_genericCounit_of_pow_smul S f X (c e) n h
    · intro i
      rw [← map_smul, ← hh i, hca']
    · intro i j
      apply ha
      rw [map_smul, map_smul, hh, hh, smul_smul, smul_smul, mul_comm]
  intro x
  obtain ⟨e, he⟩ := hb ((LinearMap.range Ψ).mkQ x)
  have h1 : P (c e) = P x := by
    have := LinearMap.congr_fun hbc e
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      LinearMap.restrictScalars_apply] at this
    rw [← this, he, hP]
  have h2 : x - c e ∈ LinearMap.range Ψ := (hexact _).1 (by rw [map_sub, h1, sub_self])
  have h3 := Submodule.add_mem _ h2 (hc e)
  rw [sub_add_cancel] at h3
  exact LinearMap.mem_range.1 h3

/-- **Stacks 05ER.** For a flat ring map inducing an isomorphism modulo the ideal generated by
`f`, the canonical module glueing functor and compatible sections are quasi-inverse equivalences
of categories. -/
@[stacks 05ER]
public theorem canonicalFunctor_sections_areQuasiInverse
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    {r : ℕ} (f : Fin r → R) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map)) :
    let c := moduleGlueingConstruction.{u, v, w} S f
    letI := c.category
    ∃ e : ModuleCat.{max u v w} R ≌ ModuleGlueingDatum.{u, v, w} S f c.comparison,
      e.functor = c.canonical ∧ e.inverse = c.sections := by
  dsimp only [moduleGlueingConstruction]
  let := moduleGlueingCategory S f (localizationComparisons f)
  have : IsIso (canonicalSectionsUnit.{u, v, w} S f) :=
    FormalGlueing.canonicalSectionsUnit_isIso R S f hflat hq
  have : IsIso (FormalGlueing.sectionsCanonicalCounit.{u, v, w} S f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    exact FormalGlueing.glueingMap_isIso_of_bijective S f (FormalGlueing.sectionsCounit S f X)
      ⟨genericCounit_injective S f hflat hq X, genericCounit_surjective S f hflat hq X⟩
      (localCounit_bijective S f X)
  exact ⟨CategoryTheory.Equivalence.mk (canonicalFunctor S f)
    (compatibleSectionsFunctor S f (localizationComparisons f))
    (asIso (canonicalSectionsUnit S f))
    (asIso (FormalGlueing.sectionsCanonicalCounit.{u, v, w} S f)),
    rfl, rfl⟩

end FormalGlueing

end

end

/-! ### Descending module maps with ideal-power torsion kernel and cokernel -/

section

@[expose] public section

end

end
