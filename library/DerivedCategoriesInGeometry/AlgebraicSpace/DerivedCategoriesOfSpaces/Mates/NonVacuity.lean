/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus

/-!
# Non-vacuity of the hypotheses of the results on mates

Non-vacuity for GL26 Lemma 2.13 and Lemmas 7.19, 7.20, 7.21 over algebraic spaces
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Qcqs.lean`,
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/BaseChange.lean`).

* The category `Sp` of quasi-compact quasi-separated algebraic spaces is not empty: over an affine,
  locally Noetherian base scheme `S` (e.g. `Spec k`) it contains the base space (`baseSp`).
  `dqcPullPushData` carries no hypothesis, and `D_qc(X)` contains a
  zero object (`AlgebraicSpace.Dqc_of_isZero`).
* For every `X` in `Sp`, the identity square on `X` is fibered (`isPullback_id`), its edge
  `q = 𝟙` is étale (AxiomMath's `isEtale_of_isIso`), and it is Tor independent (`torIndep_id`,
  since flat implies Tor independent): the hypotheses of `isIso_theta_of_isEtale`,
  `isIso_theta_of_torIndep`, `isIso_upperTimesXi_of_torIndep` and (two copies) of
  `isPullback_and_torIndep_and_beta_vert_comp` hold
  (`isIso_theta_of_isEtale_id`, `torIndep_and_isIso_theta_and_isIso_upperTimesXi_id`,
  and, in `library/TopicsForDerivedCategoriesInGeometry/Reflexivity/EssentiallyDenseCharts.lean`,
  `isPullback_and_torIndep_vert_comp_id`).

## Main results

* `DCAG.Mates.isPullback_id`: the identity square on an object of `Sp` is fibered.
* `DCAG.Mates.isEtale_id`: the identity is étale (AxiomMath's `isEtale_of_isIso`).
* `DCAG.Mates.torIndep_id`: the identity square is Tor independent (the identity is flat).
* `DCAG.Mates.isIso_theta_of_isEtale_id`: Lemma 7.19 applies: the identity square on any
  object of `Sp`.

## References

* [GL26] Lemma 2.13.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- Over an affine, locally Noetherian base scheme `S`, the base space is an object of `Sp`: it is
a Noetherian algebraic space (`AlgebraicSpace.isNoetherianSpace_baseSpace`), in particular
quasi-compact and quasi-separated. -/
def baseSp
    [IsAffine S] [IsLocallyNoetherian S] : Sp B S hS :=
  ⟨AlgebraicSpace.baseSpace B S hS, isQcqs_iff.2 ⟨(isNoetherianSpace_baseSpace B S hS).1,
    (isNoetherianSpace_baseSpace B S hS).2.1⟩⟩

/-- `Sp` is not empty over an affine, locally Noetherian base scheme. -/
theorem nonempty_sp
    [IsAffine S] [IsLocallyNoetherian S] : Nonempty (Sp B S hS) :=
  ⟨baseSp B S hS⟩

variable (X : Sp B S hS)

/-- The identity square on an object of `Sp` is fibered. -/
theorem isPullback_id : IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
    (𝟙 X : X ⟶ X).hom :=
  IsPullback.id_vert (𝟙 X.obj)

/-- The identity is étale (AxiomMath's `isEtale_of_isIso`). -/
theorem isEtale_id : IsEtale B S hS (𝟙 X : X ⟶ X).hom.hom :=
  isEtale_of_isIso B S hS (𝟙 X.obj.1)

/-- The identity square is Tor independent (the identity is flat). -/
theorem torIndep_id :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom :=
  torIndep_iff.2 (Space.torIndependent_of_isFlat_left _ _
    (isFlat_of_isEtale B S hS (isEtale_id X)))

/-- **Lemma 7.19 applies**: the identity square on any object of `Sp`. -/
theorem isIso_theta_of_isEtale_id :
    IsIso (dqcPullPushData.theta (commSq_of_isPullback (isPullback_id X))) :=
  isIso_theta_of_isEtale (isPullback_id X) (isEtale_id X)

/-- **Lemma 7.20 applies**: for the identity square on any object of `Sp`, (3) holds, hence (1)
and (2). -/
theorem torIndep_and_isIso_theta_and_isIso_upperTimesXi_id :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom ∧
      IsIso (dqcPullPushData.theta (commSq_of_isPullback (isPullback_id X))) ∧
      IsIso (dqcPullPushData.xi (commSq_of_isPullback (isPullback_id X))
        (upperTimesAdj (𝟙 X)) (upperTimesAdj (𝟙 X))) :=
  ⟨torIndep_id X,
    isIso_theta_of_torIndep (isPullback_id X) (torIndep_id X),
    isIso_upperTimesXi_of_torIndep (isPullback_id X) (torIndep_id X)⟩

end DCAG.Mates
