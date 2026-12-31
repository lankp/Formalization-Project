/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/IdealLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Evaluation of sheaves of modules preserves zero morphisms

## Main results

* `CategoryTheory.SheafOfModules.evaluation_preservesZeroMorphisms`: the functor of sections over an
  object preserves zero morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

universe v u

namespace CategoryTheory.SheafOfModules

/-- The functor of sections of a sheaf of modules over an object preserves zero morphisms. -/
instance evaluation_preservesZeroMorphisms {C : Type*} [Category C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (W : Cᵒᵖ) :
    (SheafOfModules.evaluation.{v} R W).PreservesZeroMorphisms where
  map_zero _ _ := rfl

end CategoryTheory.SheafOfModules
