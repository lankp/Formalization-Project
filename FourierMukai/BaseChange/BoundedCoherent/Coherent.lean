/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Supported.PullbackPushforward
public import FourierMukai.BaseChange.Properness.PreservesPerfect
public import FourierMukai.IntegralTransform.Kernels.Basic
public import FourierMukai.WeakApproximability.AlgebraicSpace.PseudoCoherent
public import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
public import FourierMukai.RelativelyPerfect.Bounded
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction

/-!
# `D^b_coh` on Noetherian algebraic spaces: proper `Rf_*`, supports (GL26 Lemma 6.12)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.  `D^b_coh(X)` is `DbCoh X`, the bounded
pseudo-coherent objects of `D_qc(X)` (GL26 §2.2).  The case without supports,
`dbCoh_push_of_isProper` (Stacks 08GK), is in
`FourierMukai/BaseChange/Properness/PreservesPerfect.lean`.

## Main results

* **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`), `dbCohSupported_push_of_isProper`:
  for `f : Y ⟶ X` proper with `X` Noetherian and `Z ⊆ |Y|` closed,
  `Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)`.
* `isProperHom_fst`, `isProperHom_snd`, `isNoetherianSpace_of_isProperHom`: permanence;
  `isClosedMap_ptsMap_of_isProperHom`: a proper morphism is closed on points.

## Implementation notes

### Formal statements

* `D^b_{coh,Z}(X)` is `DbCohSupported X Z`: `D^b_coh(X)` with `Supp(E) ⊆ Z` (`AlgebraicSpace.supp`,
  GL26 §2.2 `sec:preliminaries_stacks_support`).
* In `dbCohSupported_push_of_isProper`, `Y` Noetherian is not assumed: it follows from `X`
  Noetherian and `f` proper (`isNoetherianSpace_of_isProperHom`).

The proofs use AxiomMath's `AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.derivedCategoryB_supportedModules_derivedPushforward` and
`AlgebraicGeometry.Space.isNoetherian_of_isProper`.  Stability of properness under base change
(Stacks 04WP) and "universally closed ⇒ closed" are AxiomMath's `isProper_isStableUnderBaseChange`
and `isClosedMap_pointsMap_of_pullback_fst_id`.

## References

* [GL26] Lemma 6.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04WP, 08FA, 08GK, 08IK, 0AFJ.
-/

public noncomputable section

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
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) : IsNoetherianSpace Y :=
  AlgebraicGeometry.Space.isNoetherian_of_isProper B.contains_terminal Y.2 X.2 hX f.hom hf

/-- A proper morphism of algebraic spaces is closed on points (it is universally closed;
AxiomMath's `isClosedMap_pointsMap_of_pullback_fst_id`). -/
theorem isClosedMap_ptsMap_of_isProperHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) : IsClosedMap (ptsMap f) :=
  isClosedMap_pointsMap_of_pullback_fst_id B S hS f.hom (hf.2.2 X.1 X.2 (𝟙 X.1))

end Permanence

/-! ### Proper pushforward -/

section Push

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X)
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
  refine ⟨dbCoh_push_of_isProper f hX hf hE.1, ?_⟩
  have hT : IsClosed (ptsMap f '' Z) := isClosedMap_ptsMap_of_isProperHom f hf Z hZc
  refine (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset X _ _).1
    (AlgebraicSpace.push_mem_dqc_supportedOn f (IntegralTransform.isQuasiCompact_of_isProper hf)
      (IntegralTransform.isQuasiSeparated_of_isProper hf) (ptsMap f '' Z) hT E hE.1.1.2 ?_).2
  exact (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset Y _ E).2
    (hE.2.trans (Set.subset_preimage_image _ _))

end Push

end FourierMukai.BaseChange
