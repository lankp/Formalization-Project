/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ReducedSingleton.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; reduced to the declarations that this library needs; names of
modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic

/-!
# The residual space at a point
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 06R0.** A monomorphism `f : Z ⟶ X` of algebraic spaces over `S` exhibits `Z` as a
*residual space* of `X` at a point `x` of `|X|` when `Z` is reduced and locally Noetherian, `|Z|`
consists of exactly one point, and that point maps to `x`. That `Z` is reduced and locally
Noetherian is meant étale-locally, by `HasEtaleLocalProperty` ([Stacks, Tag 03E6]). -/
@[stacks 06R0]
def IsResidualSpaceAt (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (x : points B S hS X)
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Z ⟶ X) : Prop :=
  IsAlgebraicSpace B S hS Z ∧ Mono f ∧
    HasEtaleLocalProperty B S hS Z (fun T : Scheme.{u} => IsReduced T) ∧
    HasEtaleLocalProperty B S hS Z (fun T : Scheme.{u} => IsLocallyNoetherian T) ∧
    Nonempty (points B S hS Z) ∧ Subsingleton (points B S hS Z) ∧
    ∀ z : points B S hS Z, pointsMap B S hS Z f z = x

end AlgebraicGeometry.Space

end
