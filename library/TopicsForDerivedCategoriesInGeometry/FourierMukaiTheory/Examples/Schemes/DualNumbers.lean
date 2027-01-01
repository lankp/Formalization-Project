/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldExtension.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
public import TopicsForDerivedCategoriesInGeometry.Duality.Defs
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatDimension.Perfect
import SchemeTheory.DeRhamCohomology.FormsTrace.PowerBasis
import SchemeTheory.Descent.SchemeProperty.Regular
import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularSchemes
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.Converse
import TopicsForDerivedCategoriesInGeometry.Duality.DualizingComplexOverField
import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorGorenstein
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumbers
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Involution
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# The dual numbers over a field

Let `k` be a field and `f : Y ⟶ Spec k` the structure morphism of `Y = Spec k[ε]`.  Every object of
`D^b_coh(Y)` is `f`-perfect and derived `f^!𝒪`-reflexive, and not every one is perfect; `f^!𝒪` is a
dualizing complex, and `f` has a Serre functor.  For every ring `R` the morphism
`Spec R[ε] ⟶ Spec R` is syntomic, and it is not smooth if `R` is regular and not zero.  A finite
extension of `k` is a faithfully flat base change.

## Main results

* `DCAG.Examples.isQuasiPerfect_and_isRelativelyPerfect_of_isRegularSpace`: for a proper
  morphism to a regular Noetherian space, bounded coherent objects are relatively perfect.
* `DCAG.Examples.exists_isRelativelyPerfect_and_not_perf` and
  `DCAG.Examples.exists_isDerivedReflexive_and_not_perf`: relatively perfect, respectively
  reflexive objects that are not perfect.
* `DCAG.Examples.isDualizingComplexOnSpace_upperShriek_dualNumberHom` and
  `DCAG.Examples.nonempty_serreFunctor_dualNumberHom`: the dualizing complex and the Serre
  functor.
* `DCAG.Examples.syntomic_specMap_dualNumber` and
  `DCAG.Examples.not_smooth_specMap_dualNumber`: `Spec R[ε] ⟶ Spec R` is syntomic and not
  smooth.
* `DCAG.Examples.extensionHom_properties`: the morphism `Spec L ⟶ Spec k`.

### Hypotheses shown to hold together

* [GL26, Theorems 1.3, 4.8 and 5.18, Corollaries 1.4 and 4.7, Propositions 4.5, 4.6, 5.12, 5.16 and
  6.2, Lemmas 5.7, 5.10 and 5.11]: an object that is relatively perfect, or relatively
  quasi-perfect, and not perfect.
* [GL26, Lemmas 8.3 and 8.5]: a derived `A`-reflexive object that is not perfect.
* [GL26b, Theorem 1.3, Lemmas 3.3, 4.3, 4.4, 4.5 and 4.6]: a dualizing complex on a space that is
  not regular, and a Gorenstein morphism, with its Serre functor, whose source is not regular.
* [GL26, Lemma 6.14, Propositions 6.15, 9.3, 9.6, 10.5, 10.11 and 10.12, Theorem 6.16, Corollary
  6.18]: a base change that is quasi-affine, flat and surjective, and not an isomorphism.
* [Lan26l, Corollary 1.5]: a syntomic morphism that is not smooth, over a base that need not be the
  spectrum of a field.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Corollary 1.5.
* [Stacks Project, Tag 0C15](https://stacks.math.columbia.edu/tag/0C15): a syntomic morphism is
  Gorenstein
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open DCAG.RelativelyPerfect
open scoped DualNumber

namespace DCAG.Examples

open AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Relatively perfect objects over a regular base -/

/-- Let `f : Y ⟶ X` be a proper morphism to a regular Noetherian algebraic space.  Every object of
`D^b_coh(Y)` is `f`-quasi-perfect and `f`-perfect. -/
theorem isQuasiPerfect_and_isRelativelyPerfect_of_isRegularSpace
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hreg : IsRegularSpace X) (hf : IsProperHom f) {E : D B S hS Y} (hE : DbCoh Y E) :
    IsQuasiPerfect f E ∧ RelativelyPerfect.IsRelativelyPerfect f E := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hq : IsQuasiPerfect f E := by
    refine ⟨hE.1.2, fun P hP ↦ Perfectness.dbCoh_le_perf_of_isRegularSpace hX.1 hreg _
      (BaseChange.dbCoh_push_of_isProper f hX hf ⟨?_, ?_⟩)⟩
    · exact Perfectness.dbqc_of_iso (((tensorBraiding _).app P).app E)
        ((Perfectness.hasFiniteFlatDimension_of_perf hY.1 hP).2 E hE.1)
    · exact RelativelyQuasiPerfect.isPseudoCoherent_tensorObj hE.2
        (Perfectness.perf_le_dbCoh hY.1 _ hP).2
  exact ⟨hq, ((BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh f hX hY hf E
    (dminusCoh_of_dbCoh hY hE)).1).2 hq⟩

/-! ### The dual numbers over a ring -/

section Syntomic

variable (R : Type u) [CommRing R]

/-- The power basis `1, ε` of `R[ε]` over `R`. -/
def dualNumberPowerBasis : PowerBasis R R[ε] where
  gen := DualNumber.eps
  dim := 2
  basis := Module.Basis.finTwoProd R
  basis_eq_pow i := by
    fin_cases i
    · exact (Module.Basis.finTwoProd_zero R).trans (pow_zero (DualNumber.eps : R[ε])).symm
    · exact (Module.Basis.finTwoProd_one R).trans (pow_one (DualNumber.eps : R[ε])).symm

/-- The morphism `Spec R[ε] ⟶ Spec R` is syntomic. -/
theorem syntomic_specMap_dualNumber :
    Syntomic (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) :=
  syntomic_specMap_of_powerBasis (dualNumberPowerBasis R)

/-- The ring `R[ε]` is not regular if `R` is not zero: its localization at a maximal ideal is not a
domain. -/
theorem not_isRegularRing_dualNumber [Nontrivial R] : ¬ IsRegularRing R[ε] := by
  intro _
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R[ε]
  have := IsRegularLocalRing.isDomain (Localization.AtPrime m)
  have h₀ : algebraMap R[ε] (Localization.AtPrime m) DualNumber.eps = 0 :=
    mul_self_eq_zero.1 (by rw [← map_mul, DualNumber.eps_mul_eps, map_zero])
  obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).1 h₀
  have hs' : s.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
  refine hs (hm.isPrime.mem_of_pow_mem 2 ?_)
  have : s ^ 2 = 0 := by
    ext <;> simp [pow_two, hs']
  exact this ▸ m.zero_mem

/-- For a regular ring `R ≠ 0`, as `ℤ` or a field, the morphism `Spec R[ε] ⟶ Spec R` is not
smooth. -/
theorem not_smooth_specMap_dualNumber [Nontrivial R] [IsRegularRing R] :
    ¬ Smooth (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) := by
  intro h
  exact not_isRegularRing_dualNumber R ((isRegular_spec_iff _).1
    (isRegular_of_smooth _ h ((isRegular_spec_iff R).2 inferInstance)))

end Syntomic

/-! ### The dual numbers over a field -/

section DualNumbers

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- On `Y = Spec k[ε]` there is an object of `D^b_coh(Y)` that is perfect relative to
`f : Y ⟶ Spec k` and not perfect. -/
theorem exists_isRelativelyPerfect_and_not_perf :
    ∃ E, DbCoh (yonedaSpace B S hS (overFieldObject hS hk σ (dualNumberHom k))) E ∧
      IsQuasiPerfect (overFieldHom hS hk σ (dualNumberHom k)) E ∧
      RelativelyPerfect.IsRelativelyPerfect (overFieldHom hS hk σ (dualNumberHom k)) E ∧
        ¬ Perf _ E := by
  have hf := isProperHom_overFieldHom (hS := hS) hk σ (dualNumberHom k)
  have hX := AlgebraicSpace.isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hY := BaseChange.isNoetherianSpace_of_isProperHom _ hX hf
  obtain ⟨E, hE, hE'⟩ : ∃ E, DbCoh _ E ∧ ¬ Perf _ E := by
    by_contra h
    push Not at h
    exact perf_ne_dbCoh_dualNumber (hS := hS) hk σ
      (le_antisymm (Perfectness.perf_le_dbCoh hY.1) h)
  have := isQuasiPerfect_and_isRelativelyPerfect_of_isRegularSpace hX
    (AlgebraicSpace.isRegularSpace_fieldSpace hk σ) hf hE
  exact ⟨E, hE, this.1, this.2, hE'⟩

/-- Let `Y = Spec k[ε]` and let `f^!` be the functor of `f : Y ⟶ Spec k` defined by a
compactification.  There is an object of `D^b_coh(Y)` that is derived `f^!𝒪`-reflexive and not
perfect. -/
theorem exists_isDerivedReflexive_and_not_perf
    (hX : IsNoetherianSpace (AlgebraicSpace.fieldSpace hS hk σ))
    (c : Duality.Compactification (overFieldHom hS hk σ (dualNumberHom k))) :
    ∃ E, DbCoh _ E ∧ Reflexivity.IsDerivedReflexive E ((Duality.upperShriek c hX.1 hX.2.1).obj
      (IntegralTransform.structureQcObj _)).obj ∧ ¬ Perf _ E := by
  have hf := isProperHom_overFieldHom (hS := hS) hk σ (dualNumberHom k)
  obtain ⟨E, hE, -, hr, hE'⟩ := exists_isRelativelyPerfect_and_not_perf (hS := hS) hk σ
  have hY := BaseChange.isNoetherianSpace_of_isProperHom _ hX hf
  exact ⟨E, hE, (Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek
    (BaseChange.isNoethSepFpHom_of_isProperHom hY hX hf) hf c hr
      hE.2).2, hE'⟩

/-- For `f : Spec k[ε] ⟶ Spec k` and `f^!` defined by a compactification, `f^!𝒪` is a dualizing
complex on `Spec k[ε]`, which is not regular ([GL26b, Lemma 3.3]). -/
theorem isDualizingComplexOnSpace_upperShriek_dualNumberHom
    (hX : IsNoetherianSpace (AlgebraicSpace.fieldSpace hS hk σ))
    (hY : IsNoetherianSpace
      (yonedaSpace B S hS (overFieldObject hS hk σ (dualNumberHom k))))
    (c : Duality.Compactification (overFieldHom hS hk σ (dualNumberHom k))) :
    IsDualizingComplexOnSpace B S hS _ (yonedaSpace B S hS
      (overFieldObject hS hk σ (dualNumberHom k))).2 hY.2.2
      ((Duality.upperShriek c hX.1 hX.2.1).obj (IntegralTransform.structureQcObj _)) :=
  have hf := isProperHom_overFieldHom (hS := hS) hk σ (dualNumberHom k)
  Duality.isDualizingComplexOnSpace_upperShriek_fieldSpace hY hX hf.1 hf.2.1 c

/-- For `f : Spec k[ε] ⟶ Spec k`, `Perf(Spec k[ε])` has an `f`-Serre functor: `f` is Gorenstein
([GL26b, Lemma 4.4]). -/
theorem nonempty_serreFunctor_dualNumberHom :
    Nonempty (Duality.SerreFunctor (overFieldHom hS hk σ (dualNumberHom k))) := by
  refine (Duality.nonempty_serreFunctor_iff_isGorenstein
    AlgebraicSpace.isNoetherianSpace_fieldSpace
    (isProperHom_overFieldHom hk σ _) (isFlatHom_overFieldHom hk σ _)).2 ?_
  have h := isGorenstein_of_syntomic _ (syntomic_specMap_dualNumber k)
  refine (isGorenstein_yoneda_map_iff B S hS _ _ (overFieldSiteHom hS hk σ (dualNumberHom k))
    (isLocallyNoetherian_fiber_of_syntomic (syntomic_specMap_dualNumber k))).2 ?_
  exact (Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber _ _).1 h

end DualNumbers

/-! ### A finite extension of fields as a base change -/

/-- Let `L` be a finite extension of a field `k`.  The morphism `t : Spec L ⟶ Spec k` is
quasi-affine, flat and surjective, and `Spec L` is Noetherian; if `L ≠ k`, then `t` is not an
isomorphism. -/
theorem extensionHom_properties {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]
    (hL : Module.finrank k L ≠ 1) :
    IsNoetherianSpace (extensionSpace (hS := hS) hk σ L) ∧
      AlgebraicSpace.IsQuasiAffineHom (AlgebraicSpace.extensionHom (hS := hS) hk σ L) ∧
      IsFlatHom (AlgebraicSpace.extensionHom (hS := hS) hk σ L) ∧
      IsSurjective B S hS (AlgebraicSpace.extensionHom (hS := hS) hk σ L).hom ∧
      ¬ IsIso (AlgebraicSpace.extensionHom (hS := hS) hk σ L) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
  refine ⟨AlgebraicSpace.isNoetherianSpace_fieldSpace, ?_, ?_, ?_, ?_⟩
  · exact AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine
      AlgebraicSpace.isNoetherianSpace_fieldSpace.2.1 _
      (inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of L)))) _
  · have : Flat g := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    exact holdsOnEveryEtaleChart_yoneda_map B S hS
      AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget (extensionObjectHom hk σ L) this
  · exact isSurjective_yoneda_map B S hS (extensionObjectHom hk σ L) (by
      have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
      exact ⟨fun y ↦ ⟨(⊥ : PrimeSpectrum L), Subsingleton.elim (α := Spec (.of k)) _ _⟩⟩)
  · intro h
    have h₁ : IsIso (yoneda.map (extensionObjectHom (hS := hS) hk σ L)) :=
      inferInstanceAs
        (IsIso ((ObjectProperty.ι _).map (AlgebraicSpace.extensionHom (hS := hS) hk σ L)))
    have h₂ : IsIso (extensionObjectHom (hS := hS) hk σ L) := isIso_of_fully_faithful yoneda _
    have h₃ : IsIso g :=
      inferInstanceAs (IsIso ((BigFppfOver.toScheme B S hS).map (extensionObjectHom hk σ L)))
    have h₄ : Function.Bijective (algebraMap k L) :=
      isIso_SpecMap_iff.1 h₃
    exact hL ((LinearEquiv.ofBijective (Algebra.linearMap k L) h₄).finrank_eq.symm.trans
      (Module.finrank_self k))

end DCAG.Examples
