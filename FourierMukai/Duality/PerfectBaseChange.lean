/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Reflexivity.Basic
public import FourierMukai.Duality.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectProperPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.PerfectFlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforwardTotalRightDerived

/-!
# The base change map of `g^×` along an étale chart, on all of `D_qc`, for `g` proper and perfect

GL26 **Lemma 2.23** (`lem:neeman188`), second part, **case (1)** (all of `D_qc`), along an étale
quasi-affine morphism `v` (for instance an étale chart by an affine scheme), for `g` proper and
**perfect** (pseudo-coherent of finite Tor dimension; for instance proper, flat and of finite
presentation, `isPerfect_of_isFlat_of_isLocallyOfFinitePresentation`):
`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`.

The same case along a **quasi-compact open immersion** `v`, with GL26's hypothesis on `f` (the base
change): `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect`, for `f` perfect (for `f`
of finite type with Noetherian target, equivalently of finite Tor dimension: Stacks 0687 / 069C,
`isPerfect_iff_hasFiniteTorDimension` in `FiniteTorDimension.lean`).  Proof: [Nee23, Lemma 5.20 (i)]
for open immersions (`isIso_upperTimesBaseChange_app_of_isPerfect_pull`), whose perfectness
hypothesis `Lv^*Rg_*c ≅ Rf_*Lu^*c` perfect holds by Stacks 0E4U for `f`
(`isPerfect_pull_push_of_isPerfect`, [Nee23, Corollary 5.18 (i)]).

`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect` is the case `v` étale and quasi-affine and
`g` perfect of `isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`
(`FlatPerfectBaseChange.lean`): then `f` is perfect too (Stacks 0E4R).

Proof: the argument of `isIso_upperTimesBaseChange_app_of_isEtale` (Stacks 0E5I; [Nee23, Lemma 5.20
(ii)]), with the trace maps at a perfect generator `M` of `D_qc(X)` invertible for every `E` by
Stacks 0GG4 (1) (AxiomMath's `isIso_smallEtalePushforwardTrace_of_isPerfect`): `Rg_*M` and
`Rf_*Lu^*M` are perfect by Stacks 0E4U (`isPerfect_derivedModulePushforward_of_isProper`).

## Main results

* `isPerfect_of_isFlat_of_isLocallyOfFinitePresentation`: A flat morphism locally of finite
  presentation is perfect (Stacks 06C2).
* `isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect`: GL26 Lemma 2.23, second part, case (1),
  along an étale quasi-affine morphism, for `g` perfect.
* `isPerfect_pull_push_of_isPerfect`: The perfectness hypothesis of
  `isIso_upperTimesBaseChange_app_of_isPerfect_pull` when `f` is proper and perfect.
* `isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect`: GL26 Lemma 2.23, second part,
  case (1), for a quasi-compact open immersion (`lem:neeman188`; [Nee23, Lemma 5.20 (i)]).

## References

* [Nee23] Lemma 5.20, Corollary 5.18.
* [GL26] Lemma 2.23.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0687, 069C, 06C2, 08H6, 08IR, 0E4R,
  0E4U, 0E5D, 0E5I, 0GG4.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A flat morphism locally of finite presentation is perfect** (Stacks 06C2): AxiomMath's
`isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation`. -/
theorem isPerfect_of_isFlat_of_isLocallyOfFinitePresentation {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y) (hfl : IsFlat B S hS g.hom)
    (hfp : IsLocallyOfFinitePresentation B S hS g.hom) : Space.IsPerfect B S hS g.hom :=
  ((isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation B S hS g.hom).2
    ⟨hfl, hfp⟩).2

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **GL26 Lemma 2.23, second part, case (1), along an étale quasi-affine morphism, for `g`
perfect** (`lem:neeman188`; Stacks 0E5I's argument with Stacks 0GG4 (1)): in a cartesian square
`W = X ×_Z Y` of Noetherian algebraic spaces with `g : X ⟶ Z` proper and perfect and
`v : Y ⟶ Z` étale and quasi-affine, the base change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is
an isomorphism for **every** `E ∈ D_qc(Z)`.  For `f` of finite Tor dimension see the module
docstring. -/
theorem isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hgperf : Space.IsPerfect B S hS g.hom)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hZN :
      IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hv : IsEtale B S hS v.hom)
    (hvqa : AlgebraicSpace.IsQuasiAffineHom v) (hvf : IsFlat B S hS v.hom)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) := by
  have hfp : IsProper B S hS f.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp
  have hfperf : Space.IsPerfect B S hS f.hom :=
    isPerfect_of_isPullback_of_isFlat B S hS inferInstance sq hvf hgperf
  refine isIso_upperTimesBaseChange_app_of_isEtale_of_isIso_trace sq hg hgp hXN hYN hv hvqa hvf E
    (fun M hM ↦ ?_) fun M hM ↦ ?_
  -- `Rg_*M` and `Rf_*Lu^*M` are perfect (Stacks 0E4U)
  · have hgM := isPerfect_derivedModulePushforward_of_isProper B S hS B.contains_terminal g hZN
      hgperf hgp M.obj hM
    rw [totalRightDerived_modulePushforward_eq] at hgM
    exact isIso_smallEtalePushforwardTrace_of_isPerfect B.contains_terminal g hg.srcQc hg.srcQs
      hg.tgtQs M E
      hZN.1 hM hgM
  · have huM := isPerfect_smallEtaleDerivedModulePullback u M.obj hM
    have hfM := isPerfect_derivedModulePushforward_of_isProper B S hS B.contains_terminal f hYN
      hfperf hfp _ huM
    rw [totalRightDerived_modulePushforward_eq] at hfM
    exact isIso_smallEtalePushforwardTrace_of_isPerfect B.contains_terminal f
      (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hg.srcQc hg.tgtQs hYN.1)
      (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hg.srcQs hYN.2.1) hYN.2.1
      ((quasicoherentDerivedModulePullback u).obj M)
      ((quasicoherentDerivedModulePullback v).obj E) hYN.1 huM hfM

/-- **The perfectness hypothesis of `isIso_upperTimesBaseChange_app_of_isPerfect_pull` when `f` is
proper and perfect** ([Nee23, Corollary 5.18 (i)], in the proper case): in a cartesian square
`W = X ×_Z Y` with `v` flat, `Y` Noetherian and `f : W ⟶ Y` proper and perfect,
`Lv^*Rg_*c ≅ Rf_*Lu^*c` (Stacks 08IR) is perfect for every compact `c ∈ D_qc(X)`: `Lu^*c` is perfect
(Stacks 08H6) and `Rf_*` preserves perfect objects (Stacks 0E4U). -/
theorem isPerfect_pull_push_of_isPerfect (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hvf : IsFlat B S hS v.hom) (hYN : IsNoetherian B S hS B.contains_terminal Y.1)
    (hfp : IsProper B S hS f.hom) (hfperf : Space.IsPerfect B S hS f.hom)
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hc : IsCompactObject.{u} c) :
    AlgebraicSpace.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj) := by
  have hcperf := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hg.qc hg.qs
    (torIndependent_of_isFlat g hvf) c.obj c.property
  have h1 := isPerfect_smallEtaleDerivedModulePullback u c.obj hcperf
  have h2 := isPerfect_derivedModulePushforward_of_isProper B S hS B.contains_terminal f hYN hfperf
    hfp _ h1
  rw [totalRightDerived_modulePushforward_eq] at h2
  exact RingedSite.IsPerfect.of_iso _ h2
    (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS g v f u sq.w c.obj)).symm

/-- **GL26 Lemma 2.23, second part, case (1), for a quasi-compact open immersion** (`lem:neeman188`;
[Nee23, Lemma 5.20 (i)]): in a cartesian square `W = X ×_Z Y` of Noetherian algebraic spaces with
`g : X ⟶ Z` proper, `v : Y ⟶ Z` a quasi-compact open immersion and `f : W ⟶ Y` perfect, the base
change map `Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for **every** `E ∈ D_qc(Z)`.  For
`f` of finite type with Noetherian target, finite Tor dimension is perfectness (Stacks 0687 / 069C,
`isPerfect_iff_hasFiniteTorDimension`); the general flat case for `f` of finite Tor dimension, as
printed, is `isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`. -/
theorem isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hZN : IsNoetherian B S hS B.contains_terminal Z.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
    (hvf : IsFlat B S hS v.hom) (hfperf : Space.IsPerfect B S hS f.hom)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isPerfect_pull sq hg hgp hXN hZN hv hvqc hYN.1 hYN.2.1 hvf
    (isPerfect_pull_push_of_isPerfect sq hg hvf hYN
      ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp) hfperf) E

end FourierMukai.Duality

#print axioms FourierMukai.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#print axioms
  FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#print axioms FourierMukai.Duality.isPerfect_pull_push_of_isPerfect
#print axioms
  FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect
