/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/OneDimensional/SmoothNormalizationPurelyInseparable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Geometrically.QuasiCompactOpen
public import SchemeTheory.Varieties.Geometrically.RegularSmooth
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic

/-!
# Geometrically regular schemes over a field are smooth

A scheme which is locally of finite type and geometrically regular over a field is smooth over the
field. At each point, geometric regularity is equivalent to smoothness ([Stacks, Tag 038X]).

## Main results

* `AlgebraicGeometry.smooth_of_isGeometricallyRegular`: a geometrically regular scheme locally of
  finite type over a field is smooth over the field.

## References

* [Stacks Project, Tag 038X](https://stacks.math.columbia.edu/tag/038X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A geometrically regular scheme which is locally of finite type over a field is smooth over the
field. See also [Stacks, Tag 038X], [EGA, IV 17.15.2] and [EGA, IV 17.5.1]. -/
@[sga "3 XI 1.2" "Proposition 1.2(i)"]
theorem smooth_of_isGeometricallyRegular (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hf : IsGeometricallyRegular f) :
    Smooth f := by
  have _ : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  exact fun x _ ↦ InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x
    ((isGeometricallyRegularAt_iff_smoothAt f x).mp (hf x))

end AlgebraicGeometry
