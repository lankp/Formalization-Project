/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Embedded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints

/-!
# Embedded points

An associated point is embedded if it is a proper specialization of another associated point.

## Main definitions

* `AlgebraicGeometry.IsEmbeddedAssociatedPoint`: an embedded associated point of a sheaf of
  modules.
* `AlgebraicGeometry.IsEmbeddedPoint`: an embedded point of a scheme.
* `AlgebraicGeometry.HasNoEmbeddedAssociatedPoints`, `AlgebraicGeometry.HasNoEmbeddedPoints`: there
  are none.

## Main results

* `Topology.eq_of_specializes_isGenericPoint`: a point that specializes to the generic point of an
  irreducible component is that point.

## References

* [Stacks Project, Tag 05AK](https://stacks.math.columbia.edu/tag/05AK)
-/

@[expose] public section

universe u

namespace Topology

/-- A point specializing to the generic point of an irreducible component is that point: its
closure would otherwise be a strictly larger irreducible closed set. -/
lemma eq_of_specializes_isGenericPoint {T : Type*} [TopologicalSpace T] [T0Space T] {Z : Set T}
    (hZ : Z ∈ irreducibleComponents T) {x : T} (hx : IsGenericPoint x Z) {y : T}
    (hyx : y ⤳ x) : y = x := by
  have hsub : Z ⊆ closure ({y} : Set T) := by
    rw [← hx.def]
    exact closure_minimal (by simpa using specializes_iff_mem_closure.mp hyx) isClosed_closure
  exact (hx.eq (show IsGenericPoint y Z from
    (hZ.2 isIrreducible_singleton.closure hsub).antisymm hsub)).symm

end Topology

namespace AlgebraicGeometry

/-- An associated point is *embedded* when it is a proper specialization of another associated
point. -/
@[stacks 05AK "part (1)"]
noncomputable abbrev IsEmbeddedAssociatedPoint {X : Scheme.{u}} (F : X.Modules) (x : X) : Prop :=
  DCAG.Divisors.IsAssociatedPoint F x ∧
    ∃ x' : X, DCAG.Divisors.IsAssociatedPoint F x' ∧ x' ⤳ x ∧ x' ≠ x

/-- A sheaf of modules has no embedded associated points. -/
noncomputable abbrev HasNoEmbeddedAssociatedPoints {X : Scheme.{u}} (F : X.Modules) : Prop :=
  ∀ x : X, ¬ IsEmbeddedAssociatedPoint F x

/-- An embedded point of a scheme is an embedded associated point of its structure sheaf. -/
@[stacks 05AK "part (2)"]
noncomputable abbrev IsEmbeddedPoint (X : Scheme.{u}) (x : X) : Prop :=
  IsEmbeddedAssociatedPoint (SheafOfModules.unit X.ringCatSheaf) x

/-- A scheme has no embedded points. -/
noncomputable abbrev HasNoEmbeddedPoints (X : Scheme.{u}) : Prop := ∀ x : X, ¬ IsEmbeddedPoint X x

end AlgebraicGeometry
