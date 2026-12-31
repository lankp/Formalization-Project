/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute

/-!
# The local ring at a generic point of a reduced scheme

The local ring of a reduced scheme at a point that is maximal for the specialization order is a
field.

## Main results

* `AlgebraicGeometry.isField_stalk_of_isMax`: this local ring is a field.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- The local ring of a reduced scheme at a point that is maximal for the specialization order is a
field. -/
theorem isField_stalk_of_isMax {X : Scheme.{u}} [IsReduced X] {x : X} (hx : IsMax x) :
    IsField (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight]
    simpa only [WithBot.coe_zero] using
      congrArg (fun d : ℕ∞ ↦ (d : WithBot ℕ∞)) (Order.coheight_eq_zero.mpr hx)
  have : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
    Ring.krullDimLE_iff.mpr (by rw [hdim]; exact le_rfl)
  exact Ring.KrullDimLE.isField_of_isReduced

end AlgebraicGeometry
