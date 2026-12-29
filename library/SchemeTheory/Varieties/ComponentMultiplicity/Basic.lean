/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Length
public import Preliminaries.Tags.StacksAttribute

/-!
# The local ring at a generic point of a reduced scheme

The local ring of a scheme at a point maximal for the specialization order is Noetherian of
Krull dimension zero; on a reduced scheme it is a field, and so has length one over itself.

## Main results

* `AlgebraicGeometry.isField_stalk_of_isMax`: the local ring at a maximal point of a reduced
  scheme is a field.

## Implementation notes

A point of a scheme is maximal for the specialization order exactly when the local ring there
has Krull dimension zero, by `AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`. On a reduced
scheme every stalk is reduced, and a reduced local ring of Krull dimension zero is a field.

The multiplicity of a one-dimensional irreducible component in Stacks Tag 0AYW is the length of
the local ring at its generic point, so on a reduced scheme every component has multiplicity
one: this is the input to the base case `e = 0` of the induction in that tag, where `X` equals
its own reduction and the component formula reads `deg(ℰ) = 1 · deg(ℰ|_C)`. The statement is
phrased in terms of maximality rather than of membership of the set of generic points of
one-dimensional components, because that set's defining property is not available outside the
module that introduces it.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- **The local ring at a maximal point of a reduced scheme is a field.** -/
theorem isField_stalk_of_isMax {X : Scheme.{u}} [IsReduced X] {x : X} (hx : IsMax x) :
    IsField (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight]
    simpa only [WithBot.coe_zero] using
      congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) (Order.coheight_eq_zero.mpr hx)
  have : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
    Ring.krullDimLE_iff.mpr (by rw [hdim]; exact le_rfl)
  exact Ring.KrullDimLE.isField_of_isReduced

end AlgebraicGeometry
