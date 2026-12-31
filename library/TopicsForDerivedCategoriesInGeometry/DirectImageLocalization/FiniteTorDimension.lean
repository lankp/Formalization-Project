/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.BoundedBelow
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.QuasicoherentBound

/-!
# Morphisms of finite Tor dimension

A morphism `a : V ⟶ W` of algebraic spaces has finite Tor dimension if there is `n ≥ 0` such that
`H^q(La^*F) = 0` for every quasi-coherent `𝒪_W`-module `F` and every `q < -n`.  Then `La^*` maps
bounded coherent complexes supported in a set `T` to bounded coherent complexes supported in
`|a|⁻¹(T)`.

## Main results

* `DCAG.DirectImageLocalization.hasGlobalFiniteTorDimension_iff`: the condition in terms of
  a lower bound.
* `DCAG.DirectImageLocalization.dbCohSupported_pull`: `La^*` on bounded coherent complexes.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 3.13 and
  Lemma 3.14 (1).

## Tags

finite Tor dimension, derived inverse image, coherent complex, support
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V W : AlgebraicSpaces B S hS}

/-- **Definition 3.13** (`def:triangulated-tor`): a morphism `a : V ⟶ W` of algebraic spaces has
finite Tor dimension (`HasGlobalFiniteTorDimension`: there is an interval outside which the
cohomology sheaves of `La^*F` vanish, for every quasi-coherent `𝒪_W`-module `F`) if and only if
there is `n ≥ 0` such that `H^q(La^*F) = 0` for every quasi-coherent `F` and every `q < -n`.  The
cohomology sheaves in positive degrees always vanish.

Source statement: "A proper morphism $a\colon V \to W$ of Noetherian algebraic spaces has
\textbf{finite Tor dimension} if there exists an integer $n \geq 0$ such that
$\mathcal{H}^q(\mathbf{L}a^\ast\mathcal{F}) = 0$ for all quasi-coherent $\mathcal{O}_W$-modules
$\mathcal{F}$ and $q < -n$." -/
@[paper Lan26m "def:triangulated-tor"]
theorem hasGlobalFiniteTorDimension_iff (a : V ⟶ W) : HasGlobalFiniteTorDimension a ↔
    ∃ n : ℕ, ∀ F : Space.Modules.{u, u} B S hS W.1 W.2, qcoh W F → ∀ q : ℤ, q < -n →
      IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) q).obj
        ((pull a).obj ((DerivedCategory.singleFunctor
          (Space.Modules.{u, u} B S hS W.1 W.2) 0).obj F))) := by
  refine ⟨fun ⟨c, _, h⟩ ↦ ⟨(-c).toNat, fun F hF q hq ↦ h F hF q fun hq' ↦ ?_⟩,
    fun ⟨n, h⟩ ↦ ⟨-n, 0, fun F hF q hq ↦ ?_⟩⟩
  · have := hq'.1
    lia
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq
    refine hq.elim (h F hF q) fun hq ↦ ?_
    let E : D B S hS W :=
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS W.1 W.2) 0).obj F
    have hE : E.IsLE 0 := inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj F).IsLE 0)
    exact (DerivedCategory.isLE_iff ((pull a).obj E) 0).1
      (isLE_smallEtaleDerivedModulePullback_obj a E 0 hE) q hq

/-- **Lemma 3.14 (1)** (`lem:triangulated-tor-regular-bounded`): let `a : V ⟶ W` be a morphism of
Noetherian algebraic spaces of finite Tor dimension.  Then `La^*` maps `D^b_{coh,T}(W)` into
`D^b_{coh,|a|⁻¹(T)}(V)`: an object `E` of the former is obtained from the objects `H^q(E)[-q]` by
finitely many cones, so `La^*E` is bounded below.

Source statement: "Suppose that $a$ has finite Tor dimension. Then $\mathbf{L}a^\ast$ maps
$D^b_{\operatorname{coh},T}(W)$ into $D^b_{\operatorname{coh},|a|^{-1}(T)}(V)$ for every closed
subset $T \subseteq |W|$."  The morphism need not be proper, nor `T` closed. -/
@[paper Lan26m "lem:triangulated-tor-regular-bounded"]
theorem dbCohSupported_pull {a : V ⟶ W} (h : HasGlobalFiniteTorDimension a)
    (hV : IsNoetherianSpace V) (hW : IsNoetherianSpace W) (T : Set (Pts W)) :
    DbCohSupported W T ≤ (DbCohSupported V (ptsMap a ⁻¹' T)).inverseImage (pull a) := by
  intro E hE
  have : (pull a).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS a
  have hb := (DerivedCategory.forall_derivedCategoryBBounded_map_obj_iff (pull a)
    (isWeakSerre_isQuasicoherentOnSite W) (isWeakSerre_isQuasicoherentOnSite V)
    (isClosedUnderColimitsOfShape_quasicoherentSheaves_schemeUniverse B S hS W.1 W.2 _)
    fun M hM ↦ derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a _
      (dbqc_singleFunctor_obj hM 0).2).2 h E hE.1.1
  obtain ⟨⟨c, -, hc, -⟩, -⟩ := (Perfectness.dbqc_iff _).1 hb
  exact ⟨(Invariance.dbCoh_iff_dminusCoh_and_isGE hV _).2
    ⟨dminusCoh_pull a hV hW E (dminusCoh_of_dbCoh hW hE.1), c, hc⟩, supp_pull_subset a hE.2⟩

end DCAG.DirectImageLocalization
