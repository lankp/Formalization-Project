/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/OverAField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.Locality
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.OverAField

/-!
# Gorenstein schemes over a field

## Main results

* `AlgebraicGeometry.isGorenstein_iff_forall_fiber_of_field`: a scheme over a field is Gorenstein if
  and only if the fibres of its structure morphism are.
* `AlgebraicGeometry.Scheme.Hom.isGorenstein_iff_isGorenstein_of_field`: a flat morphism to the
  spectrum of a field is Gorenstein if and only if its source is.

## References

* [Stacks Project, Tag 0C05](https://stacks.math.columbia.edu/tag/0C05)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a morphism to a nonempty scheme whose residue field inclusions are
isomorphisms. Then `X` is Gorenstein if and only if every fibre of `f` is. -/
theorem isGorenstein_iff_forall_fiber_of_isIso_fromSpecResidueField {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hne : Nonempty Y)
    (hres : ∀ y : Y, IsIso (Y.fromSpecResidueField y)) :
    (∀ y : Y, IsGorenstein (f.fiber y)) ↔ IsGorenstein X := by
  have key (y : Y) : IsGorenstein (f.fiber y) ↔ IsGorenstein X := by
    have := isIso_fiberι_of_isIso_fromSpecResidueField f y (hres y)
    exact isGorenstein_iff_of_iso (asIso (f.fiberι y))
  exact (forall_congr' key).trans (forall_const Y)

/-- A scheme over a field is Gorenstein if and only if every fibre of its structure morphism is. -/
theorem isGorenstein_iff_forall_fiber_of_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    (∀ y : Spec (.of k), IsGorenstein (f.fiber y)) ↔ IsGorenstein X :=
  isGorenstein_iff_forall_fiber_of_isIso_fromSpecResidueField f inferInstance
    (isIso_fromSpecResidueField_of_field k)

/-- A flat morphism with locally Noetherian fibres to the spectrum of a field is Gorenstein if and
only if its source is. -/
theorem Scheme.Hom.isGorenstein_iff_isGorenstein_of_field (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Flat f]
    (hf : ∀ y : Spec (.of k), IsLocallyNoetherian (f.fiber y)) :
    f.IsGorenstein hf ↔ _root_.AlgebraicGeometry.IsGorenstein X := by
  rw [Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber f hf,
    ← isGorenstein_iff_forall_fiber_of_field k f]
  exact and_iff_right inferInstance

end AlgebraicGeometry
