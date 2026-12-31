/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Setup/Field.lean
StacksFrontier/AlgebraicGeometry/Chow/FieldSituation/Base.lean
StacksFrontier/AlgebraicGeometry/Chow/Degrees/ZeroCycleDegree.lean
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/CurveDeltaDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.Varieties.Defs.Dimension.Catenary

/-!
# The base situation of a field

The spectrum of a field, with the dimension function zero, is a base situation for Chow homology.

## Main definitions

* `AlgebraicGeometry.fieldBaseDimensionFunction`: the base dimension function on the spectrum of a
  field, taking every point to zero.
* `DCAG.Chow.fieldDimensionFunction`: the zero dimension function on the spectrum of a field.
* `DCAG.Chow.fieldChowSituation`: the spectrum of a field with the dimension function zero, as a
  base situation.

## Main results

* `AlgebraicGeometry.Scheme.isUniversallyCatenary_spec_of_field`: the spectrum of a field is
  universally catenary.

## References

* [Stacks Project, Tag 02QL](https://stacks.math.columbia.edu/tag/02QL)
* [Stacks Project, Tag 02QM](https://stacks.math.columbia.edu/tag/02QM)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- The base dimension function on the spectrum of a field, taking every point to zero. -/
@[stacks 02QM "field_base_dimension_function"]
abbrev fieldBaseDimensionFunction (k : Type u) [Field k] :
    AlgebraicGeometry.Spec (.of k) → ℤ := fun _ ↦ 0

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- The spectrum of a field is universally catenary. -/
theorem isUniversallyCatenary_spec_of_field (k : Type u) [Field k] :
    IsUniversallyCatenary (AlgebraicGeometry.Spec (.of k)) :=
  fun X g _ ↦ isCatenarySpace_of_locallyOfFiniteType_over_field k X g

end AlgebraicGeometry.Scheme

namespace DCAG.Chow

/-- The zero dimension function on the spectrum of a field. -/
def fieldDimensionFunction (k : Type u) [Field k] :
    DimensionFunction (AlgebraicGeometry.Spec (.of k)) where
  toFun := AlgebraicGeometry.fieldBaseDimensionFunction k
  strictAnti_specializes := fun {x y} _ hne ↦ absurd (Subsingleton.elim x y) hne
  step_immediate := fun {x y} h ↦ absurd (Subsingleton.elim x y) h.2.1

/-- The spectrum of a field with the dimension function zero, as a base situation. -/
@[stacks 02QM "the spectrum of a field with the zero dimension function is a Situation 02QL"]
abbrev fieldChowSituation (k : Type u) [Field k] : ChowSituation.{u} where
  S := AlgebraicGeometry.Spec (.of k)
  isUniversallyCatenary := Scheme.isUniversallyCatenary_spec_of_field k
  dimensionFunction := fieldDimensionFunction k

/-- The dimension function of the base situation of a field is zero. -/
@[simp]
theorem fieldChowSituation_dimensionFunction (k : Type u) [Field k]
    (x : (fieldChowSituation k).S) : (fieldChowSituation k).dimensionFunction x = 0 :=
  rfl

/-- The base scheme of the base situation of a field is the spectrum of that field. -/
@[simp]
theorem fieldChowSituation_S (k : Type u) [Field k] :
    (fieldChowSituation k).S = AlgebraicGeometry.Spec (.of k) :=
  rfl

/-- The base scheme of the base situation of a field has at most one point. -/
instance (k : Type u) [Field k] : Subsingleton (fieldChowSituation k).S :=
  inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))

/-- The base scheme of the base situation of a field has a point. -/
instance (k : Type u) [Field k] : Nonempty (fieldChowSituation k).S :=
  inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))

/-- The spectrum of a field is a Jacobson space. -/
instance fieldChowSituation_jacobsonSpace (k : Type u) [Field k] :
    JacobsonSpace (fieldChowSituation k).S :=
  inferInstanceAs (JacobsonSpace (AlgebraicGeometry.Spec (CommRingCat.of k)))

end DCAG.Chow
