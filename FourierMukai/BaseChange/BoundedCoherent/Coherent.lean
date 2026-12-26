/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Supported.PullbackPushforward
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.IntegralTransform.Kernels.Basic
import FourierMukai.WeakApproximability.AlgebraicSpace.PseudoCoherent
import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
import FourierMukai.RelativelyPerfect.Bounded
import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction

/-!
# `D^b_coh` on Noetherian algebraic spaces: proper `Rf_*`, supports (GL26 Lemma 6.12)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.  `D^b_coh(X)` is `Spaces.DbCoh X`, the bounded
pseudo-coherent objects of `D_qc(X)` (GL26 §2.2).

## Results

* `dbCoh_iff_of_isNoetherian`: on a Noetherian `X`, `D^b_coh(X)` is the bounded objects of
  `D(𝒪_X)` with coherent cohomology sheaves, AxiomMath's `derivedCategoryBBounded isCoherent`
  (Stacks 08IK).
* `BaseChange.dbCoh_push_of_isProper`: for `f : Y ⟶ X` proper with `X` Noetherian,
  `Rf_* D^b_coh(Y) ⊆ D^b_coh(X)` (Stacks 08GK; the support of a coherent module on `Y` is proper
  over `X` because `f` is).
* **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`), `dbCohSupported_push_of_isProper`:
  for `f : Y ⟶ X` proper with `X` Noetherian and `Z ⊆ |Y|` closed,
  `Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)`.
* `isProperHom_fst`, `isProperHom_snd`, `isNoetherianSpace_of_isProperHom`: permanence.

## Rendering

* `D^b_{coh,Z}(X)` is `DbCohSupported X Z`: `D^b_coh(X)` with `Supp(E) ⊆ Z` (`AlgebraicSpace.supp`,
  GL26 §2.2 `sec:preliminaries_stacks_support`).
* In `dbCohSupported_push_of_isProper`, `Y` Noetherian is not assumed: it follows from `X`
  Noetherian and `f` proper (`isNoetherianSpace_of_isProperHom`).

## Implementation notes

The proofs use AxiomMath's `AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.derivedCategoryB_supportedModules_derivedPushforward`,
`AlgebraicGeometry.Space.derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport`
(Stacks 08GK), `AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper`,
`AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite` and
`AlgebraicGeometry.Space.isNoetherian_of_isProper`.  Stability of properness under base change
(Stacks 04WP) and "universally closed ⇒ closed" are AxiomMath's `isProper_isStableUnderBaseChange`
and `isClosedMap_pointsMap_of_pullback_fst_id`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Permanence of properness and Noetherianity -/

section Permanence

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- The first projection `Y₁ ×_S Y₂ ⟶ Y₁` is proper when `f₂` is (Stacks 04WP, AxiomMath's
`isProper_isStableUnderBaseChange`). -/
theorem isProperHom_fst (hf₂ : IsProperHom f₂) : IsProperHom (pullback.fst f₁ f₂) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ f₂).flip
    hf₂

/-- The second projection `Y₁ ×_S Y₂ ⟶ Y₂` is proper when `f₁` is (Stacks 04WP). -/
theorem isProperHom_snd (hf₁ : IsProperHom f₁) : IsProperHom (pullback.snd f₁ f₂) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f₁ f₂) hf₁

/-- An algebraic space proper over a Noetherian algebraic space is Noetherian. -/
theorem isNoetherianSpace_of_isProperHom
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) : IsNoetherianSpace hZ Y :=
  AlgebraicGeometry.Space.isNoetherian_of_isProper hZ Y.2 X.2 hX f.hom hf

/-- A proper morphism of algebraic spaces is closed on points (it is universally closed;
AxiomMath's `isClosedMap_pointsMap_of_pullback_fst_id`). -/
theorem isClosedMap_ptsMap_of_isProperHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) : IsClosedMap (ptsMap f) :=
  isClosedMap_pointsMap_of_pullback_fst_id B S hS f.hom (hf.2.2 X.1 X.2 (𝟙 X.1))

end Permanence

/-! ### `D^b_coh` on a Noetherian space -/

/-- AxiomMath's `D^b_Coh(𝒪_X)`: the bounded objects of `D(𝒪_X)` all of whose cohomology sheaves
are coherent (`derivedCategoryBBounded isCoherent`, the form in which Stacks 08GK is stated).
On a Noetherian space it is `DbCoh X` (`dbCoh_iff_of_isNoetherian`). -/
abbrev DbCohAx (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)

section Noetherian

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X)

include hX in
/-- **Stacks 08IK**: on a Noetherian algebraic space, `D^b_coh(X)` (bounded pseudo-coherent
objects of `D_qc(X)`) is the bounded objects of `D(𝒪_X)` with coherent cohomology sheaves. -/
theorem dbCoh_iff_of_isNoetherian (E : D B S hS X) : DbCoh X E ↔ DbCohAx X E := by
  constructor
  · rintro ⟨⟨hb, hq⟩, hpc⟩
    exact ⟨hb, fun n =>
      { toIsQuasicoherentOnSite := hq n
        toIsCoherentOnSite := (((AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian B S
          hS) X.1 X.2 hZ hX E hq).1 hpc).2 n }⟩
  · rintro ⟨hb, hc⟩
    have hq : Dqc X E := fun n => (hc n).toIsQuasicoherentOnSite
    exact ⟨⟨hb, hq⟩, ((AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian B S hS) X.1 X.2
      hZ hX E hq).2 ⟨hb.2, fun n => (hc n).toIsCoherentOnSite⟩⟩

end Noetherian

/-! ### Proper pushforward -/

section Push

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

variable
  (hZ : B.Contains (⊤_ Scheme.{u}))
  {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
  (hf : IsProperHom f)

include hX hf in
/-- **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`).  Let `f : Y ⟶ X` be a proper
morphism of algebraic spaces with `X` Noetherian and `Z ⊆ |Y|` a closed subset.  Then
`Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)`.

Proof: `Rf_*E ∈ D^b_coh(X)` by Stacks 08GK (`BaseChange.dbCoh_push_of_isProper`); `f(Z)` is closed
since `f` is proper; `Supp(E) ⊆ Z ⊆ f⁻¹(f(Z))`, so Lemma A.3 (`lem:support_for_pushforward`,
`AlgebraicSpace.push_mem_dqc_supportedOn`, for the quasi-compact quasi-separated `f`) gives
`Rf_*E ∈ D_{qc,f(Z)}(X)`.  `Y` is Noetherian since `X` is (module docstring, "Rendering").  The
proof uses Stacks 08GK, 08IK, 08FA, 0AFJ and the theorems used in
`BaseChange.dbCoh_push_of_isProper`.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces. Choose
a closed subset $Z\subseteq |Y|$. Then $\mathbf{R}f_\ast D^b_{\operatorname{coh},Z}(Y) \subseteq
D^b_{\operatorname{coh},f(Z)}(X)$."  The statement implies the printed one: `Y` is not assumed
Noetherian, which follows from `X` Noetherian and `f` proper. -/
@[paper GL26 "lem:pushforward_coherent_support_is_image"]
theorem dbCohSupported_push_of_isProper
    {Z : Set (Pts Y)} (hZc : IsClosed Z)
    {E : D B S hS Y} (hE : DbCohSupported Y Z E) :
    DbCohSupported X (ptsMap f '' Z) ((push f).obj E) := by
  refine ⟨dbCoh_push_of_isProper hZ f hX hf hE.1, ?_⟩
  have hT : IsClosed (ptsMap f '' Z) := isClosedMap_ptsMap_of_isProperHom f hf Z hZc
  refine (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset X _ _).1
    (AlgebraicSpace.push_mem_dqc_supportedOn f (IntegralTransform.isQuasiCompact_of_isProper hf)
      (IntegralTransform.isQuasiSeparated_of_isProper hf) (ptsMap f '' Z) hT E hE.1.1.2 ?_).2
  exact (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset Y _ E).2
    (hE.2.trans (Set.subset_preimage_image _ _))

end Push

end FourierMukai.BaseChange
