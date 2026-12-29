/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullbackMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonProperFlat
public import TopicsForDerivedCategoriesInGeometry.Duality.FlatPerfectBaseChange

/-!
# Vanishing of tensor products with the right adjoint of a proper flat direct image

Let `p : Q ⟶ Y` be a proper flat morphism of finite presentation.  Then `p^×y ≅ Lp^*y ⊗^L p^×𝒪_Y`,
so `F ⊗ Lp^*y = 0` implies `F ⊗ p^×y = 0`; the converse holds if tensoring with `p^×𝒪_Y` reflects
zero objects, a condition that descends along flat coverings of `Y`.

## Main results

* `isZero_tensorObj_pull_iff_isZero_tensorObj_upperTimes`: the equivalence.
* `nonempty_pullQc_upperTimes_structure_iso`: base change of `p^×𝒪_Y`.
* `isZero_of_isZero_tensorObj_upperTimes_of_isPullback`: descent of the condition.

## References

* [Nee23], Lemmas 5.20 and 6.5.
* [Stacks Project, Tag 0E5U](https://stacks.math.columbia.edu/tag/0E5U)

## Tags

Grothendieck duality, relative dualizing complex, flat base change
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `p : Q ⟶ Y` be proper, flat and of finite presentation, with `Y` quasi-compact and
quasi-separated.  Suppose that `F ⊗ p^×𝒪_Y = 0` only for `F = 0`, for `F ∈ D_qc(Q)`.  Then
`F ⊗ Lp^*y = 0` if and only if `F ⊗ p^×y = 0`, as `p^×y ≅ Lp^*y ⊗ p^×𝒪_Y` ([Stacks, Tag 0E5U]). -/
theorem isZero_tensorObj_pull_iff_isZero_tensorObj_upperTimes {Q Y : AlgebraicSpaces B S hS}
    (p : Q ⟶ Y) (hp : IsQcqsHom p) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hpp : IsProper B S hS p.hom) (hpf : IsFlat B S hS p.hom)
    (hpfp : IsFinitePresentation B S hS p.hom)
    (hω : ∀ F : D B S hS Q, AlgebraicSpace.Dqc Q F → IsZero (tensorObj F
      ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)).obj) → IsZero F)
    {F : D B S hS Q} (hF : AlgebraicSpace.Dqc Q F) (y : (AlgebraicSpace.Dqc Y).FullSubcategory) :
    IsZero (tensorObj F ((pull p).obj y.obj)) ↔
      IsZero (tensorObj F ((upperTimes p hp).obj y).obj) := by
  have := isIso_quasicoherentDerivedCompareWithPullback_app_of_isProper B.contains_terminal p hYqc
    hp.tgtQs hpp hpf
    hpfp y
  let ω := ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)).obj
  let e : tensorObj ((pull p).obj y.obj) ω ≅ ((upperTimes p hp).obj y).obj :=
    (AlgebraicSpace.Dqc Q).ι.mapIso (@asIso _ _ _ _ _ this)
  let e' : tensorObj (tensorObj F ((pull p).obj y.obj)) ω ≅
      tensorObj F ((upperTimes p hp).obj y).obj :=
    (tensorAssoc ((pull p).obj y.obj) ω).app F ≪≫ ((tensor Q).obj F).mapIso e
  exact ⟨fun h ↦ (isZero_tensorObj_left h ω).of_iso e'.symm, fun h ↦ hω _
    (qcohDerived_smallEtaleDerivedTensor Q _ _ hF ((pullQc p).obj y).property) (h.of_iso e')⟩

/-- Let `p : Q ⟶ Y` be proper, `v : Y' ⟶ Y` flat, and let the base change `p' : Q' ⟶ Y'` of `p` be
perfect, all spaces being Noetherian.  Then `Lw^*p^×𝒪_Y ≅ p'^×𝒪_{Y'}` ([Nee23, Lemma 5.20 (i)]). -/
theorem nonempty_pullQc_upperTimes_structure_iso {Q' Q Y' Y : AlgebraicSpaces B S hS}
    {w : Q' ⟶ Q} {p' : Q' ⟶ Y'} {p : Q ⟶ Y} {v : Y' ⟶ Y} (sq : IsPullback w p' p v)
    (hp : IsQcqsHom p) (hp' : IsQcqsHom p') (hpp : IsProper B S hS p.hom)
    (hpp' : Space.IsPerfect B S hS p'.hom) (hQN : IsNoetherian B S hS B.contains_terminal Q.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hYN' :
      IsNoetherian B S hS B.contains_terminal Y'.1)
    (hvf : IsFlat B S hS v.hom) :
    Nonempty ((pullQc w).obj ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)) ≅
      (upperTimes p' hp').obj (derivedStructureSheaf B S hS Y'.1 Y'.2)) := by
  have h := isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq hp hpp hQN hYN hYN' hvf hpp'
    (derivedStructureSheaf B S hS Y.1 Y.2)
  exact ⟨@asIso _ _ _ _ _ h ≪≫
    (upperTimes p' hp').mapIso (quasicoherentDerivedPullbackUnitIso v)⟩

/-- **Descent along a flat covering**: in the situation of
`nonempty_pullQc_upperTimes_structure_iso` let `v` be surjective.  If `F ⊗ p'^×𝒪_{Y'} = 0` only for
`F = 0`, then `F ⊗ p^×𝒪_Y = 0` only for `F = 0`. -/
theorem isZero_of_isZero_tensorObj_upperTimes_of_isPullback {Q' Q Y' Y : AlgebraicSpaces B S hS}
    {w : Q' ⟶ Q} {p' : Q' ⟶ Y'} {p : Q ⟶ Y} {v : Y' ⟶ Y} (sq : IsPullback w p' p v)
    (hp : IsQcqsHom p) (hp' : IsQcqsHom p') (hpp : IsProper B S hS p.hom)
    (hpp' : Space.IsPerfect B S hS p'.hom) (hQN : IsNoetherian B S hS B.contains_terminal Q.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hYN' :
      IsNoetherian B S hS B.contains_terminal Y'.1)
    (hvf : IsFlat B S hS v.hom) (hvs : IsSurjective B S hS v.hom)
    (hω : ∀ F : D B S hS Q', AlgebraicSpace.Dqc Q' F → IsZero (tensorObj F
      ((upperTimes p' hp').obj (derivedStructureSheaf B S hS Y'.1 Y'.2)).obj) → IsZero F)
    {F : D B S hS Q} (hF : AlgebraicSpace.Dqc Q F) (h : IsZero (tensorObj F
      ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)).obj)) : IsZero F := by
  have hwf : IsFlat B S hS w.hom := isFlat_of_isPullback_of_isAlgebraicSpace B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sq) Y'.2 Y.2 hvf
  obtain ⟨e⟩ := nonempty_pullQc_upperTimes_structure_iso sq hp hp' hpp hpp' hQN hYN hYN' hvf
  refine AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective w hwf
    (isSurjective_of_isPullback B S hS sq.flip hvs) F hF (hω _ ((pullQc w).obj ⟨F, hF⟩).property ?_)
  exact ((pull w).map_isZero h).of_iso (((tensor Q').obj ((pull w).obj F)).mapIso
    ((AlgebraicSpace.Dqc Q').ι.mapIso e).symm ≪≫
      ((smallEtaleDerivedPullbackTensorIso w).app (F, _)).symm)

end DCAG.Duality
