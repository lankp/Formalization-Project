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
# Inverse image of an equivariant quasi-coherent module along an equivariant morphism

Let `G` be a group algebraic space over an algebraic space `B`, acting on two algebraic spaces
`X` and `Y` over `B`, and let `f : X ⟶ Y` be a morphism over `B` which is equivariant for the
two actions.  The inverse image `f^*ℱ` of a `G`-equivariant quasi-coherent `𝒪_Y`-module
`(ℱ, α)` of Stacks 043T again carries a transition morphism: reindex `α` along the morphism
`1_G × f : G ×_B X ⟶ G ×_B Y` of action spaces, and conjugate the result by the comparisons
`g^* ∘ f^* ≅ (f ≫ g)^*` of Stacks 03LU.  This file constructs that transition morphism and
identifies it.

Two commuting squares make the construction possible, and both come for free from the
hypotheses on `f`: the action square, because `f` is equivariant, and the projection square,
because `f` is a morphism over `B` and `1_G × f` is defined by a universal property.

## Implementation notes

In the category `AlgebraicGeometry.Space.Modules` of `𝒪`-modules on a small étale ringed topos,
a definition whose body is a chain of `≫` is for practical purposes unfoldable: reducing the
composition field of that `CategoryTheory.Category` instance opens the whole topos.  So every
composite built here is named — `CategoryTheory.comp₃` for a triple composite and
`AlgebraicGeometry.Space.modulePullbackUnflatten` for the conjugation by two comparison
isomorphisms — and each definition is related to its factors by a `rfl` equation lemma that
costs a single delta step.  No statement below depends on this; it is only why the bodies are
spelled the way they are.

## References

* [Stacks Project, Tag 043T](https://stacks.math.columbia.edu/tag/043T)
* [Stacks Project, Tag 043H](https://stacks.math.columbia.edu/tag/043H)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.Space

variable {𝒞 : BigFppfSite.{u}} {S : Scheme.{u}} {hS : 𝒞.Contains S}
  {B : (BigFppfOver 𝒞 S hS)ᵒᵖ ⥤ Type u} {hB : IsAlgebraicSpace 𝒞 S hS B}

/-! ### The reindexing form of the transition morphisms of Stacks 043T -/

/-- Reindexing a transition morphism is the reindexing of the inverse-image calculus.  The
identification holds by definition; it is recorded because the elaborator does not perform the
unfolding on its own.

It is stated at arbitrary algebraic spaces and an arbitrary morphism on purpose.  Instantiating
it is a single delta step, whereas asking for the same equation directly at a concrete morphism
into an action space makes the elaborator unfold that action space through the chosen limit cone
of the fibre product, and then the composition of
`AlgebraicGeometry.Space.Modules`, which does not terminate within the budget. -/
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
