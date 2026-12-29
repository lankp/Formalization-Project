/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeAtGenericPointsRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MoreOnFlatness.Flattening.FreeAtGenericPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Representing the generic-rank functor: the formal part

For a smooth family with geometrically irreducible fibres, the functor `H_p` of Stacks 05MR tests
whether a finite type quasi-coherent module is free of rank `p` near each fibre's generic point.
This file supplies the formal glue for its representability, which does not depend on the
construction of a representing subscheme: the functor is subterminal, so a morphism into the
base represents it exactly when the schemes over the base satisfying the condition are those
whose structure morphism factors through it.

## Main results

* `AlgebraicGeometry.FreeAtGenericPointsSituation.representableByOfFactorizationCriterion`
  turns the elementary form into a `CategoryTheory.Functor.RepresentableBy`, and
  `AlgebraicGeometry.FreeAtGenericPointsSituation.factorizationCriterion_of_representableBy`
  recovers the elementary form from a representation, so the two are equivalent.

Tag 05UC itself is
`AlgebraicGeometry.FreeAtGenericPointsSituation.exists_immersion_representableBy` and
`AlgebraicGeometry.FreeAtGenericPointsSituation.finitePresentation_hom_of_representableBy`.

## Implementation notes

The functor's values are `ULift (PLift _)` of a proposition, hence subsingletons, and the
morphisms of `Over S` into an object with monomorphic structure morphism form a subsingleton
too. A natural bijection between two subsingletons is determined by its mere existence, which
is why `FactorizationCriterion` — an equivalence of propositions — already produces a
`RepresentableBy`: no compatibility with composition has to be checked.

## References

* [Stacks Project, Tag 05UC](https://stacks.math.columbia.edu/tag/05UC)
-/

@[expose] public section

open CategoryTheory

universe v u

namespace AlgebraicGeometry

namespace FreeAtGenericPointsSituation

/-- Morphisms into an object of a slice category with monomorphic structure morphism are
unique: their components to the source agree after composition with that structure
morphism. -/
theorem subsingleton_over_hom_of_mono {C : Type*} [Category C] {X : C} {W : Over X}
    (hW : Mono W.hom) (T : Over X) : Subsingleton (T ⟶ W) :=
  ⟨fun a b ↦ Over.OverMorphism.ext ((cancel_mono W.hom).mp (by rw [Over.w, Over.w]))⟩

/-- A subterminal functor on a slice category is represented by an object with monomorphic
structure morphism as soon as the two have the same sections at every object: both sides are
subsingletons, so the bijections exist and their compatibility with composition is
automatic. -/
noncomputable def representableByOfSubsingleton {C : Type*} [Category C] {X : C}
    (G : (Over X)ᵒᵖ ⥤ Type v) [∀ T, Subsingleton (G.obj T)] (W : Over X) (hW : Mono W.hom)
    (h : ∀ T : Over X, Nonempty (G.obj (Opposite.op T)) ↔ Nonempty (T ⟶ W)) :
    G.RepresentableBy W where
  homEquiv {T} :=
    letI := subsingleton_over_hom_of_mono hW T
    { toFun := fun a ↦ ((h T).mpr ⟨a⟩).some
      invFun := fun x ↦ ((h T).mp ⟨x⟩).some
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  homEquiv_comp _ _ := Subsingleton.elim _ _

end FreeAtGenericPointsSituation

end AlgebraicGeometry
