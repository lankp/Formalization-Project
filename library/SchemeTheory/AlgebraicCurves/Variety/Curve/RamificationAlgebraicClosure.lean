/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/RamificationAlgebraicClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Morphisms.CohenMacaulay.FieldExtensionStalk
public import SchemeTheory.MoreOnMorphisms.AffineBaseChange
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Varieties.Smooth.Regular
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.MoreOnAlgebra.DiscreteValuationRing.RamificationIndex
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.Topology.Dimension.Krull

/-!
# Ramification on passing to an algebraic closure

For a smooth curve over a field, the ramification index at a closed point after extending
scalars to an algebraic closure is the inseparable degree of the original residue field.

## Implementation notes

The base-changed curve is the categorical pullback along the map of spectra induced by the
chosen algebraic closure. The algebra structures on the residue field and on the two local
rings are the canonical maps induced by the curve morphism and by the pullback projection.
The numerical ramification index is
`DCAG.DiscreteValuationRing.Ramification.ramificationIdx`, which is defined for local rings
and agrees with the discrete-valuation-ring ramification index in this setting.

## References

* [Stacks Project, Tag 0C1G](https://stacks.math.columbia.edu/tag/0C1G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Ramification at a closed point of a smooth curve -/

/-- The residue field at a closed point of a scheme locally of finite type over a field is a
finite extension of that field. -/
@[ega "I 6.4.2" "necessity", sga "6 X 7.17.5" "partial"]
public theorem residueField_finite_of_closed_point (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    Module.Finite k (X.residueField x) := by
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : LocallyOfFiniteType (X.fromSpecResidueField x) := by
    have hclosedImmersion := isClosed_singleton_iff_isClosedImmersion.mp hx
    infer_instance
  have hcomp : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := inferInstance
  rw [← f.SpecMap_residueFieldMap_fromSpecResidueField x] at hcomp
  simp only [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, Spec.map_comp] at hcomp
  simp only [← Spec.map_comp] at hcomp
  change LocallyOfFiniteType (Spec.map _) at hcomp
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hcomp
  let : Algebra.FiniteType k (X.residueField x) := by
    change RingHom.FiniteType (algebraMap k (X.residueField x))
    convert hcomp using 1
    simp only [RingHom.algebraMap_toAlgebra]
    rw [← Scheme.Γevaluation_naturality]
    simp only [Scheme.Γevaluation, Scheme.evaluation, Category.assoc]
  exact finite_of_finite_type_of_isJacobsonRing _ _

end AlgebraicGeometry

end
