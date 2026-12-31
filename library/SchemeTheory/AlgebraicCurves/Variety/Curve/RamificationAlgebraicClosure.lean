/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/RamificationAlgebraicClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.MoreOnAlgebra.DiscreteValuationRing.RamificationIndex
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Morphisms.CohenMacaulay.FieldExtensionStalk
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# The residue field of a closed point

The residue field of a closed point of a scheme locally of finite type over a field $k$ is a finite
extension of $k$.

## Main results

* `AlgebraicGeometry.residueField_finite_of_closed_point`: $[\kappa(x) : k] < \infty$ for $x$
  closed.

## References

* [Stacks Project, Tag 01TB](https://stacks.math.columbia.edu/tag/01TB)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The residue field of a closed point of a scheme locally of finite type over a field $k$ is a
finite extension of $k$. -/
@[ega "I 6.4.2" "necessity", sga "6 X 7.17.5" "partial"]
theorem residueField_finite_of_closed_point (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    Module.Finite k (X.residueField x) := by
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    inferInstance
  have hcomp : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := inferInstance
  rw [← f.SpecMap_residueFieldMap_fromSpecResidueField x] at hcomp
  simp only [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, Spec.map_comp] at hcomp
  simp only [← Spec.map_comp] at hcomp
  change LocallyOfFiniteType (Spec.map _) at hcomp
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hcomp
  have : Algebra.FiniteType k (X.residueField x) := by
    change RingHom.FiniteType (algebraMap k (X.residueField x))
    convert hcomp using 1
    simp only [RingHom.algebraMap_toAlgebra]
    rw [← Scheme.Γevaluation_naturality]
    simp only [Scheme.Γevaluation, Scheme.evaluation, Category.assoc]
  exact finite_of_finite_type_of_isJacobsonRing _ _

end AlgebraicGeometry

end
