/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Limits.Defs

/-!
# The cartesian squares of the base change to a system of rings

Let `f : Y ⟶ Spec R` be a morphism from an algebraic space, and `(R_j)` a directed system of
`R`-algebras with colimit `R_∞`.  The squares formed by the spaces `Y_j = Y ×_{Spec R} Spec R_j`,
their vertex `Y_∞` and the spectra of the rings are cartesian.

## Main results

* `FourierMukai.DirectImageLocalization.isPullback_baseChangeSystem_toBase`,
  `FourierMukai.DirectImageLocalization.isPullback_baseChangeSystem_limitToBase`: over `Spec R`.
* `FourierMukai.DirectImageLocalization.isPullback_baseChangeSystem_transition`,
  `FourierMukai.DirectImageLocalization.isPullback_baseChangeSystem_proj`: over `Spec R_i`.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

limit, base change, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open CategoryTheory.PullbackData FourierMukai.AlgebraicSpace

namespace FourierMukai.DirectImageLocalization

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  {Y : AlgebraicSpaces B S hS} (f : Y ⟶ Affine.space U) {J : Type*} [Preorder J]
  (T : LimitSystem U J)

/-- The square of `Y_j`, `Y`, `Spec R_j` and `Spec R` is cartesian. -/
theorem isPullback_baseChangeSystem_toBase (j : J) :
    IsPullback ((baseChangeSystem f T).toBase j) (baseChangeSystemSnd f T j) f
      (representedSpaceMap B S hS (T.toBase j)) :=
  .of_hasPullback _ _

/-- The square of `Y_∞`, `Y`, `Spec R_∞` and `Spec R` is cartesian. -/
theorem isPullback_baseChangeSystem_limitToBase :
    IsPullback (baseChangeSystem f T).limitToBase (baseChangeSystemLimitSnd f T) f
      (representedSpaceMap B S hS T.limitToBase) :=
  .of_hasPullback _ _

/-- For `i ≤ j` the square of `Y_j`, `Y_i`, `Spec R_j` and `Spec R_i` is cartesian. -/
theorem isPullback_baseChangeSystem_transition {i j : J} (h : i ≤ j) :
    IsPullback ((baseChangeSystem f T).transition h) (baseChangeSystemSnd f T j)
      (baseChangeSystemSnd f T i) (representedSpaceMap B S hS (T.transition h)) :=
  (T.map (schemeSpaceFunctor B S hS)).isPullback_baseChange_transition f h

/-- The square of `Y_∞`, `Y_j`, `Spec R_∞` and `Spec R_j` is cartesian. -/
theorem isPullback_baseChangeSystem_proj (j : J) :
    IsPullback ((baseChangeSystem f T).proj j) (baseChangeSystemLimitSnd f T)
      (baseChangeSystemSnd f T j) (representedSpaceMap B S hS (T.proj j)) :=
  (T.map (schemeSpaceFunctor B S hS)).isPullback_baseChange_proj f j

/-- If the transition morphisms `Spec R_j ⟶ Spec R_j` are identities, so are those of `Y_j`. -/
theorem baseChangeSystem_transition_self (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _) (j : J) :
    (baseChangeSystem f T).transition (le_refl j) = 𝟙 _ :=
  (T.map (schemeSpaceFunctor B S hS)).baseChange_transition_self f
    (fun j ↦ (congrArg _ (hT₀ j)).trans ((schemeSpaceFunctor B S hS).map_id _)) j

end FourierMukai.DirectImageLocalization
