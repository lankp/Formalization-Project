/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
public import TopicsForDerivedCategoriesInGeometry.Duality.FiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectPushforward
public import TopicsForDerivedCategoriesInGeometry.Duality.ProperRestriction

/-!
# Flat base change for `g^×` where the base change has finite Tor-dimension

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `g : X ⟶ Z` proper and
`v : Y ⟶ Z` flat, such that `f : W ⟶ Y` has finite Tor-dimension.  Then the base change map
`Lu^*g^×E ⟶ f^×Lv^*E` ([Stacks, Tag 0E5D]) is an isomorphism for every `E ∈ D_qc(Z)`.  This is the
second part of [GL26, Lemma 2.23], case (1), and a case of [Nee23, Lemma 5.20 (i)]
(`isIso_upperTimesBaseChange_app_of_isPseudoCoherent`).

## Main results

* `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`: the statement for `f` perfect.
* `isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`: the statement for `f` of
  finite Tor-dimension.

## References

* [GL26, Lemma 2.23]
* [Nee23, Lemma 5.20]
* [Stacks, Tags 0687, 069C and 0E5D]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section General

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **Lemma 2.23** (`lem:neeman188`), second part, case (1), for `f` perfect: in a cartesian square
`W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper, `v : Y ⟶ Z` flat and
`f : W ⟶ Y` perfect, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` ([Stacks, Tag 0E5D]) is an
isomorphism for every `E ∈ D_qc(Z)`.  It is a case of [Nee23, Lemma 5.20 (i)]
(`isIso_upperTimesBaseChange_app_of_isPseudoCoherent`).

Source statement: More generally, consider a fibered square of Noetherian algebraic spaces
\begin{displaymath} \begin{tikzcd} W & X \\ Y & Z \arrow["u", from=1-1, to=1-2] \arrow["f"',
from=1-1, to=2-1] \arrow["g", from=1-2, to=2-2] \arrow["v"', from=2-1, to=2-2] \end{tikzcd}
\end{displaymath} where $v$ is flat and $g$ is proper. Then the base change morphism
$\mathbf{L}u^\ast g^\times E \to f^\times \mathbf{L} v^\ast E$ is an isomorphism if one of the
following conditions holds: (1) $f$ is of finite tor-dimension and $E\in D_{\operatorname{qc}}(Z)$

As `f` is proper with Noetherian target, it is perfect if and only if it has finite Tor-dimension
(`isPerfect_iff_hasFiniteTorDimension`, [Stacks, Tag 0687]); the statement for `f` of finite
Tor-dimension is `isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`. -/
@[paper GL26 "lem:neeman188" "second part (1), f perfect"]
theorem isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hZN : IsNoetherian B S hS B.contains_terminal Z.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (hvf : IsFlat B S hS v.hom) (hfperf : Space.IsPerfect B S hS f.hom)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isPseudoCoherent sq hg hZN.1 hYN.1 hYN.2.1 hvf
    ((isPseudoCoherent_iff_isLocallyOfFiniteType B S hS X.2 Z.2 hZN.2.2 g.hom).2 hgp.2.1.1)
    (fun C hC ↦ isPseudoCoherent_pushQc_of_isCompactObject hg hgp hXN hZN
      ⟨C, qcohDerived_of_isPerfect B S hS X C hC⟩
      ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs _).2 hC))
    (hasFiniteTorDimension_of_isPerfect f hfperf) E

/-- **GL26 Lemma 2.23** (`lem:neeman188`), second part, case (1), as stated: in a cartesian square
`W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper, `v : Y ⟶ Z` flat and
`f : W ⟶ Y` of finite Tor dimension, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an
isomorphism for every `E ∈ D_qc(Z)`.

`f` is proper (a base change of `g`), in particular locally of finite type, with Noetherian
target, so it is perfect (Stacks 0687 / 069C, `isPerfect_of_hasFiniteTorDimension`), and
`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect` applies.

The other cases of Lemma 2.23 are `isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension`
(first part, case (1),
`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/ShriekFiniteTorDimension.lean`),
`isIso_shriekBaseChange_app_of_isFlat` and `isIso_upperTimesBaseChange_app_of_isFlat` (case (2),
`library/TopicsForDerivedCategoriesInGeometry/Duality/FlatBoundedBaseChange.lean`), and their étale
and open-immersion forms
`isIso_shriekBaseChange_app_of_isEtale`, `isIso_shriekBaseChange_app_of_isOpenImmersion`,
`isIso_upperTimesBaseChange_app_of_isEtale`, `isIso_upperTimesBaseChange_app_of_isOpenImmersion`.

Source statement: More generally, consider a fibered square of Noetherian algebraic spaces
\begin{displaymath} \begin{tikzcd} W & X \\ Y & Z \arrow["u", from=1-1, to=1-2] \arrow["f"',
from=1-1, to=2-1] \arrow["g", from=1-2, to=2-2] \arrow["v"', from=2-1, to=2-2] \end{tikzcd}
\end{displaymath} where $v$ is flat and $g$ is proper. Then the base change morphism
$\mathbf{L}u^\ast g^\times E \to f^\times \mathbf{L} v^\ast E$ is an isomorphism if one of the
following conditions holds: (1) $f$ is of finite tor-dimension and $E\in D_{\operatorname{qc}}(Z)$
-/
@[paper GL26 "lem:neeman188" "(second part, (1))"]
theorem isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension
    (sq : IsPullback u f g v) (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hZN :
      IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hvf : IsFlat B S hS v.hom)
    (hftd : HasFiniteTorDimension f) (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  exact isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq hg hgp hXN hZN hYN hvf
    (isPerfect_of_hasFiniteTorDimension f hYN hfp.2.1.1 hftd) E

end General

end DCAG.Duality

#print axioms
  DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect
