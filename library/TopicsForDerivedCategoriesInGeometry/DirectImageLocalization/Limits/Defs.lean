/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import Preliminaries.Categories.PullbackData.LimitSystem
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The base change of an algebraic space to a system of rings

Let `f : Y ⟶ Spec R` be a morphism from an algebraic space, and `(R_j)` a directed system of
`R`-algebras with colimit `R_∞`, given as a system `T` of affine schemes over `Spec R` with vertex
`Spec R_∞`.  This file defines the system of the fibre products `Y_j = Y ×_{Spec R} Spec R_j`.

## Main definitions

* `DCAG.DirectImageLocalization.baseChangeSystem`: the system `(Y_j)` with vertex `Y_∞`.
* `DCAG.DirectImageLocalization.baseChangeSystemSnd`: the projections `Y_j ⟶ Spec R_j`.
* `DCAG.DirectImageLocalization.baseChangeSystemLimitSnd`: the projection
  `Y_∞ ⟶ Spec R_∞`.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

limit, base change, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open CategoryTheory.PullbackData DCAG.AlgebraicSpace

namespace DCAG.DirectImageLocalization

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  {Y : AlgebraicSpaces B S hS} (f : Y ⟶ Affine.space U) {J : Type*} [Preorder J]
  (T : LimitSystem U J)

/-- The system of the fibre products `Y_j = Y ×_{Spec R} Spec R_j`, with vertex
`Y_∞ = Y ×_{Spec R} Spec R_∞` ([Lan26m, Lemma 2.15]). -/
def baseChangeSystem : LimitSystem Y J :=
  (T.map (schemeSpaceFunctor B S hS)).baseChange f

/-- The projection `Y_j ⟶ Spec R_j`. -/
def baseChangeSystemSnd (j : J) : (baseChangeSystem f T).stage j ⟶ Affine.space (T.stage j) :=
  pullback.snd _ _

/-- The projection `Y_∞ ⟶ Spec R_∞`. -/
def baseChangeSystemLimitSnd : (baseChangeSystem f T).limit ⟶ Affine.space T.limit :=
  pullback.snd _ _

end DCAG.DirectImageLocalization
