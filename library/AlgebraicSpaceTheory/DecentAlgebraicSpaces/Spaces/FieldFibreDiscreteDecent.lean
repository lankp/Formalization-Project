/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreDiscreteDecent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverFieldSpecialization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport

/-!
# Discrete fibers and quasi-finite morphisms

Let `f : X ⟶ Y` be a morphism of algebraic spaces locally of finite type and `X_k` its fiber over a
field-valued point `Spec k ⟶ Y`.  Then `|X_k|` is discrete if and only if `f` is quasi-finite at the
points over the given one.

## Main results

* `AlgebraicGeometry.Space.setFibre_eq_of_class_eq`,
  `AlgebraicGeometry.Space.isQuasiFiniteAboveFieldValuedPoint_iff_of_class_eq`: the fiber of
  `|f|`, and quasi-finiteness at its points, depend only on the point of `|Y|`.
* `AlgebraicGeometry.Space.dimension_fieldFibre_le_zero_of_isDiscreteFieldFibrePoints`: a discrete
  fiber has dimension at most `0`.
* `AlgebraicGeometry.Space.isDiscreteFieldFibrePoints_iff_isQuasiFiniteAboveFieldValuedPoint`: the
  equivalence (Stacks 0ACK).

## References

* [Stacks Project, Tag 0ACA](https://stacks.math.columbia.edu/tag/0ACA)
* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Field-valued points that represent the same point of `|Y|` have the same fiber in `|X|`. -/
theorem setFibre_eq_of_class_eq (f : X ⟶ Y) (p q : FieldValuedPoint B S hS Y)
    (h : q.class B S hS Y = p.class B S hS Y) :
    setFibre B S hS f q = setFibre B S hS f p := by
  ext x
  change _ = q.class B S hS Y ↔ _
  rw [h]
  exact Iff.rfl

/-- Quasi-finiteness of `f` at the points over a field-valued point depends only on the point of
`|Y|` that it represents. -/
theorem isQuasiFiniteAboveFieldValuedPoint_iff_of_class_eq (f : X ⟶ Y)
    (p q : FieldValuedPoint B S hS Y) (h : q.class B S hS Y = p.class B S hS Y) :
    IsQuasiFiniteAboveFieldValuedPoint B S hS f q ↔
      IsQuasiFiniteAboveFieldValuedPoint B S hS f p := by
  change (∀ x ∈ setFibre B S hS f q, _) ↔ (∀ x ∈ setFibre B S hS f p, _)
  rw [setFibre_eq_of_class_eq B S hS f p q h]

/-- Let `f` be locally of finite type and `X_k` its fiber over a field-valued point.  If `|X_k|` is
discrete, then `dim X_k ≤ 0`. -/
theorem dimension_fieldFibre_le_zero_of_isDiscreteFieldFibrePoints
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hft : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y)
    (hXk : IsAlgebraicSpace B S hS (fieldFibre B S hS f p))
    (h : IsDiscreteFieldFibrePoints B S hS f p) :
    dimension B S hS (fieldFibre B S hS f p) hXk ≤ 0 :=
  dimension_le_zero_of_discreteTopology_points B S hS hXk p.contained p.toBase rfl
    (pullback.snd f (fieldMorphism B S hS Y p))
    (isLocallyOfFiniteType_snd_fieldFibre B S hS hX hY hft p) h

/-- **Stacks 0ACK**, (5) and (8).  Let `f` be locally of finite type and `X_k` its fiber over a
field-valued point.  Then `|X_k|` is discrete if and only if `f` is quasi-finite at the points over
the given one. -/
@[stacks 0ACK "conditions (5) and (8)"]
theorem isDiscreteFieldFibrePoints_iff_isQuasiFiniteAboveFieldValuedPoint
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hft : IsLocallyOfFiniteType B S hS f) (p : FieldValuedPoint B S hS Y) :
    IsDiscreteFieldFibrePoints B S hS f p ↔
      IsQuasiFiniteAboveFieldValuedPoint B S hS f p := by
  have hXk : IsAlgebraicSpace B S hS (fieldFibre B S hS f p) :=
    isAlgebraicSpace_pullback B S hS f (fieldMorphism B S hS Y p) hX
      (isAlgebraicSpace_yoneda B S hS p.siteObject) hY
  exact ⟨fun h ↦ isQuasiFiniteAboveFieldValuedPoint_of_isLocallyQuasiFinite_snd_fieldFibre
      B S hS hX hY hft p hXk
      ((isLocallyQuasiFinite_snd_fieldFibre_iff_dimension_le_zero B S hS hX hY hft p hXk).2
        (dimension_fieldFibre_le_zero_of_isDiscreteFieldFibrePoints B S hS hX hY hft p hXk h)),
    isDiscreteFieldFibrePoints_of_isQuasiFiniteAboveFieldValuedPoint B S hS hX hY hft p hXk⟩

end AlgebraicGeometry.Space

end
