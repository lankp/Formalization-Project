/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EquivariantPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.TransitionTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc

/-!
# Two descriptions of the inverse images of transition morphisms

Reindexing a morphism `α : a^*ℱ ⟶ b^*ℱ` of modules along `f` by
`AlgebraicGeometry.Space.transitionReindex` is the reindexing
`AlgebraicGeometry.Space.modulePullbackReindex` of the calculus of inverse images.  For equal
morphisms `f = g` the identification `AlgebraicGeometry.Space.pullbackTransport` of `f^*ℱ` with
`g^*ℱ` is the one given by the equality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.Space

variable {𝒞 : BigFppfSite.{u}} {S : Scheme.{u}} {hS : 𝒞.Contains S}
  {B : (BigFppfOver 𝒞 S hS)ᵒᵖ ⥤ Type u} {hB : IsAlgebraicSpace 𝒞 S hS B}

/-! ### The reindexing form of transition morphisms -/

/-- Reindexing a transition morphism is the reindexing of the calculus of inverse images. The
identification holds by definition, for arbitrary algebraic spaces and an arbitrary morphism. -/
theorem transitionReindex_eq_modulePullbackReindex {U V W : AlgebraicSpaces 𝒞 S hS}
    (F : Modules.{u, u} 𝒞 S hS U.1 U.2) {a b : V ⟶ U}
    (α : (modulePullback 𝒞 S hS a).obj F ⟶ (modulePullback 𝒞 S hS b).obj F) (f : W ⟶ V) :
    transitionReindex 𝒞 S hS F α f = modulePullbackReindex f α :=
  rfl

/-- The canonical identification of the inverse images along two equal morphisms is the
transport along the corresponding equality of functors. -/
theorem pullbackTransport_eq_eqToHom {T X : AlgebraicSpaces 𝒞 S hS}
    (F : Modules.{u, u} 𝒞 S hS X.1 X.2) {f g : T ⟶ X} (h : f = g) :
    pullbackTransport F h =
      eqToHom (congrArg (fun k : T ⟶ X => (modulePullback 𝒞 S hS k).obj F) h) :=
  rfl

end AlgebraicGeometry.Space

end
