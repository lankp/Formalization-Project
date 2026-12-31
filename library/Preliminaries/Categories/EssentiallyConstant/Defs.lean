/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.CategoryTheory.Limits.Opposites
import Preliminaries.Categories.EssentiallyConstant.Transport
public import Preliminaries.Categories.EssentiallyConstant.IndObject
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Essentially constant systems

A diagram on a filtered category whose transition morphisms from some index on are isomorphisms is
an essentially constant ind-object, and dually for pro-objects. An inverse system on a directed set
is essentially constant if it is so as a pro-object.

## Main definitions

* `CategoryTheory.IsEssentiallyConstantInverseSystem`: essentially constant inverse systems

## Main results

* `CategoryTheory.isEssentiallyConstantInd_of_isEventuallyConstantFrom`: eventually constant
  diagrams on filtered categories are essentially constant
* `CategoryTheory.isEssentiallyConstantInd_op_of_isEventuallyConstantTo`: the dual statement -/

@[expose] public section

namespace CategoryTheory

open Limits Opposite EssentiallyConstantInd

universe v u v' u'

section Diagram

variable {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]

/-- A diagram on a filtered category such that all morphisms out of `i₀` are mapped to isomorphisms
is an essentially constant ind-object. -/
theorem isEssentiallyConstantInd_of_isEventuallyConstantFrom [IsFiltered J] {M : J ⥤ C} {i₀ : J}
    (h : M.IsEventuallyConstantFrom i₀) : IsEssentiallyConstantInd M :=
  ⟨Cocone.mk (M.obj i₀) h.cocone.ι, i₀, 𝟙 _, by simp, fun j ↦
    ⟨IsFiltered.max i₀ j, IsFiltered.leftToMax i₀ j, IsFiltered.rightToMax i₀ j, by
      simp [Functor.IsEventuallyConstantFrom.coconeιApp]⟩⟩

/-- A diagram on a cofiltered category such that all morphisms to `i₀` are mapped to isomorphisms is
an essentially constant pro-object. -/
theorem isEssentiallyConstantInd_op_of_isEventuallyConstantTo [IsCofiltered J] {M : J ⥤ C} {i₀ : J}
    (h : M.IsEventuallyConstantTo i₀) : IsEssentiallyConstantInd M.op :=
  isEssentiallyConstantInd_of_isEventuallyConstantFrom (i₀ := op i₀) fun {_} f ↦
    have := h f.unop
    inferInstanceAs (IsIso (M.map f.unop).op)

end Diagram

section System

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] {C : Type u'} [Category.{v'} C]

/-- An inverse system `M : Iᵒᵖ ⥤ 𝒞` on a directed set is essentially constant if it is an
essentially constant pro-object. -/
@[stacks 05PV "directed inverse system"]
def IsEssentiallyConstantInverseSystem (M : Iᵒᵖ ⥤ C) : Prop :=
  IsEssentiallyConstantInd M.op

/-- A directed inverse system whose transition morphisms into some index are all isomorphisms is
an essentially constant inverse system. -/
theorem isEssentiallyConstantInverseSystem_of_isEventuallyConstantTo {M : Iᵒᵖ ⥤ C} {i₀ : Iᵒᵖ}
    (h : M.IsEventuallyConstantTo i₀) : IsEssentiallyConstantInverseSystem M :=
  isEssentiallyConstantInd_op_of_isEventuallyConstantTo h

end System

end CategoryTheory
