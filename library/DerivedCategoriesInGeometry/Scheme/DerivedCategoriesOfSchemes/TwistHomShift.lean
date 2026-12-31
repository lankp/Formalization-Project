/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCohomologyGrowth
public import Preliminaries.CohomologyOfSheaves.Extensions.ExtFromStructureSheaf
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCoherenceUnique
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerMapSuccessor
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullbackMultiplication
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DerivedTwist
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Pasting
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence

/-!
# Extensions between powers of an ample invertible module

Let `X` be a proper scheme over a Noetherian ring with an ample invertible module `𝓛`. By Serre
vanishing there is `d` such that `Hom(𝓛^a, 𝓛^b[n]) = 0` in `D(𝒪_X)` for `n ≠ 0` and `b - a ≥ d`.
For `n < 0` this is AxiomMath's `DerivedCategory.zExt_subsingleton_of_neg_and_bijective_mk₀`
(Tag 06XS (2)), the vanishing of negative extensions in any abelian category.

## Main results

* `AlgebraicGeometry.exists_forall_subsingleton_hom_tensorPowModule_shift`: the statement above.

## References

* [Bal09, Lemmas 5.2 and 7.12]
* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
* [Stacks Project, Tag 0B5T](https://stacks.math.columbia.edu/tag/0B5T)
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- `Hom(𝓛^a, 𝓛^b[n]) = 0` if `H^n(X, 𝓛^{b - a}) = 0`: the twist by `𝓛^{-a}` is an equivalence of
`D(𝒪_X)` that takes `𝓛^a` to `𝒪_X` and `𝓛^b` to `𝓛^{b - a}`. -/
private theorem subsingleton_hom_tensorPowModule_shift_of_isZero {X : Scheme.{u}} (L : X.Modules)
    [IsInvertibleModule X L] {a b : ℤ} {c n : ℕ} (hc : b + -a = c)
    (hz : IsZero (Hgroup X.ringCatSheaf ⊤ n (tensorPowModule X L (c : ℤ)))) : Subsingleton
      ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L a) ⟶
        ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L b))⟦(n : ℤ)⟧) := by
  let T := DCAG.Chow.twistFunctor (tensorPowModule X L (-a))
  let F := T.mapDerivedCategory
  have : F.IsEquivalence := DCAG.Injectives.mapDerivedCategory_isEquivalence T
  let S := DerivedCategory.singleFunctor X.Modules 0
  let eA : F.obj (S.obj (tensorPowModule X L a)) ≅ S.obj (SheafOfModules.unit X.ringCatSheaf) :=
    (T.mapDerivedCategorySingleFunctor 0).app _ ≪≫ S.mapIso
      (DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleInvIsoRight X L a)
  let eB : F.obj ((S.obj (tensorPowModule X L b))⟦(n : ℤ)⟧) ≅
      (S.obj (tensorPowModule X L (c : ℤ)))⟦(n : ℤ)⟧ :=
    (F.commShiftIso (n : ℤ)).app _ ≪≫ (shiftFunctor _ (n : ℤ)).mapIso
      ((T.mapDerivedCategorySingleFunctor 0).app _ ≪≫ S.mapIso
        (tensorPowModuleAddIso X L b (-a) ≪≫ eqToIso (by rw [hc])))
  have h₀ : Subsingleton (S.obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (S.obj (tensorPowModule X L (c : ℤ)))⟦(n : ℤ)⟧) :=
    (DCAG.Cohomology.SpaceModules.derivedHomEquivCohomology X.ringCatSheaf
      (tensorPowModule X L (c : ℤ)) n).toEquiv.subsingleton_congr.2
        (AddCommGrpCat.isZero_iff_subsingleton.1 hz)
  exact ⟨fun x y ↦ F.map_injective ((cancel_mono eB.hom).1 ((cancel_epi eA.inv).1
    (h₀.elim _ _)))⟩

/-- **Serre vanishing for extensions of powers of an ample module.** For `X` proper over a
Noetherian ring and `𝓛` ample there is a natural number `d` such that `Hom(𝓛^a, 𝓛^b[n]) = 0` for
all `n ≠ 0` and all integers `a`, `b` with `b - a ≥ d`. -/
theorem exists_forall_subsingleton_hom_tensorPowModule_shift {X : Scheme.{u}} {R : Type u}
    [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) :
    ∃ d : ℕ, ∀ a b n : ℤ, d ≤ b - a → n ≠ 0 → Subsingleton
      ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L a) ⟶
        ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L b))⟦n⟧) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (tensorPowModule X L 0) :=
    have h : IsInvertibleModule X (tensorPowModule X L 0) := inferInstance
    have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (tensorPowModule X L 0) := h
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  obtain ⟨d, hd⟩ :=
    DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      f (tensorPowModule X L 0) L hL
  refine ⟨d, fun a b n hab hn ↦ ?_⟩
  rcases lt_or_ge n 0 with hneg | hnn
  · exact (DerivedCategory.zExt_subsingleton_of_neg_and_bijective_mk₀ _ _).1 n hneg
  lift n to ℕ using hnn
  obtain ⟨c, hc⟩ : ∃ c : ℕ, b + -a = c := ⟨(b - a).toNat, by lia⟩
  exact subsingleton_hom_tensorPowModule_shift_of_isZero L hc
    ((hd c n (by lia) (by lia)).of_iso ((Hfunctor X.ringCatSheaf ⊤ n).mapIso
      (eqToIso (by rw [zero_add]) ≪≫ (tensorPowModuleAddIso X L 0 c).symm)))

end AlgebraicGeometry
