/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BetaPasting
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality

/-!
# The `^*`-`^×` base change map over algebraic spaces

For a fibered square `q' ≫ p = p' ≫ q` of quasi-compact quasi-separated algebraic spaces with
invertible `^*`-`_*` base change map `θ`, the `^*`-`^×` base change map
`β : L(q')^* p^× ⟶ (p')^× Lq^*` is the mate of `θ⁻¹` for the adjunctions `Rp_* ⊣ p^×` and
`Rp'_* ⊣ (p')^×` (Guisado Villalgordo–Lank (GL26), Lemma-Definition 7.15,
`def:upper_star_upper_cross_bc`).

## Main definitions

* `upperTimesBeta`: the `^*`-`^×` base change map of a fibered square.

## Implementation notes

`β` is the base change map of Stacks 0E5D
(`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`), and it is invertible for `p`
proper, flat and of finite presentation between Noetherian spaces (GL26 Lemma 9.1,
`isIso_upperTimesBeta_app_of_isProper`); both are in
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/BetaBaseChangeMap.lean`.

## References

* GL26, §7.2, Lemma-Definition 7.15 (`def:upper_star_upper_cross_bc`).
* Stacks Project, tag 0E5D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace

namespace DCAG.BaseChange

open DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The `^*`-`^×` base change map** `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` (Stacks 0E5D; GL26
Lemma-Definition 7.15, `def:upper_star_upper_cross_bc`) of a fibered square of quasi-compact
quasi-separated algebraic spaces with invertible `^*`-`_*` base change map `θ_□`: `Mates.betaQc` of
the square, with the invertibility as an explicit argument.  An abbreviation, so that the API of
`Mates.betaQc` applies to it. -/
abbrev upperTimesBeta {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso (dqcPullPushData.theta (commSq_of_isPullback sq))) :
    upperTimes p ⋙ dqcPullPushData.pull q' ⟶
      dqcPullPushData.pull q ⋙ upperTimes p' :=
  haveI : IsIso (thetaQc (commSq_of_isPullback sq)) := hθ
  betaQc (commSq_of_isPullback sq)

end DCAG.BaseChange
