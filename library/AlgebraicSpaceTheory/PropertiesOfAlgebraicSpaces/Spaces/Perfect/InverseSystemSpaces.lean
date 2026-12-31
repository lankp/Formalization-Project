/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LimitDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# The spaces and morphisms of a directed inverse system of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.DescentSituation.stage`,
  `AlgebraicGeometry.Space.DescentSituation.limitSpace`: the spaces `X_i` of the system and its
  limit `X`, as objects of the category of algebraic spaces.
* `AlgebraicGeometry.Space.DescentSituation.transition`,
  `AlgebraicGeometry.Space.DescentSituation.projection`: the morphisms `X_j ⟶ X_i` for `i ≤ j` and
  `X ⟶ X_i`.

## References

* [Stacks Project, Tag 09RH](https://stacks.math.columbia.edu/tag/09RH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace DescentSituation

variable {B S hS} {I : Type v} [Preorder I]
  [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)

/-- The space `X_i` of the system, as an object of the category of algebraic spaces. -/
def stage (i : I) : AlgebraicSpaces B S hS := ⟨D.system.obj (op i), D.algebraicSpace i⟩

/-- The limit `X` of the system, as an object of the category of algebraic spaces. -/
def limitSpace : AlgebraicSpaces B S hS := ⟨D.limitCone.pt, D.limitAlgebraicSpace⟩

/-- The transition morphism `X_j ⟶ X_i` for `i ≤ j`. -/
def transition {i j : I} (h : i ≤ j) : D.stage j ⟶ D.stage i :=
  ObjectProperty.homMk (D.system.map (homOfLE h).op)

/-- The projection `X ⟶ X_i` from the limit. -/
def projection (i : I) : D.limitSpace ⟶ D.stage i :=
  ObjectProperty.homMk (D.limitCone.π.app (op i))

/-- The transition morphisms are compatible with composition. -/
theorem transition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) :
    D.transition hjk ≫ D.transition hij = D.transition hik := by
  apply ObjectProperty.hom_ext
  exact (D.system.map_comp _ _).symm.trans (congrArg D.system.map (Subsingleton.elim _ _))

/-- The projections are compatible with the transition morphisms. -/
theorem projection_comp_transition {i j : I} (h : i ≤ j) :
    D.projection j ≫ D.transition h = D.projection i := by
  apply ObjectProperty.hom_ext
  change D.limitCone.π.app (op j) ≫ D.system.map (homOfLE h).op = D.limitCone.π.app (op i)
  exact D.limitCone.w (homOfLE h).op

end DescentSituation

end AlgebraicGeometry.Space
