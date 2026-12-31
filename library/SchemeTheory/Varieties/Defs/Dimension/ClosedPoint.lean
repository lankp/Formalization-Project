/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/ClosedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Defs.Dimension.Formula

/-!
# Dimension at a closed point of a scheme over a field

The dimension at a closed point of a scheme locally of finite type over a field is the Krull
dimension of the local ring at that point.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_eq_krullDimOfRing_stalk`: the dimension at a closed point
  is the dimension of the local ring.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The dimension at a closed point of a scheme locally of finite type over a field is the Krull
dimension of the local ring at that point. -/
@[stacks 0A21 "dimension_at_closed_point"]
theorem topologicalKrullDimAt_eq_krullDimOfRing_stalk
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    topologicalKrullDimAt X x = ringKrullDim (X.presheaf.stalk x) := by
  have h := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hspec : X.fromSpecResidueField x ≫ f =
      Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x) := by
    rw [← f.SpecMap_residueFieldMap_fromSpecResidueField, ← Scheme.Γevaluation_naturality,
      Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, ← Spec.map_comp, ← Spec.map_comp]
    simp only [Scheme.Γevaluation, Scheme.evaluation, Category.assoc]
  have hcomp : LocallyOfFiniteType (Spec.map
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x)) := hspec ▸ inferInstance
  have : Algebra.FiniteType k (X.residueField x) := HasRingHomProperty.Spec_iff.mp hcomp
  have : Module.Finite k (X.residueField x) := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsAlgebraic k (X.residueField x) := Algebra.IsAlgebraic.of_finite _ _
  simpa [trdeg_eq_zero] using h

end AlgebraicGeometry

end
