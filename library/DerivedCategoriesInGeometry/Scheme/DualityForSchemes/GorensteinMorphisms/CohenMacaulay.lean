/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCohenMacaulay
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Basic

/-!
# Gorenstein morphisms are Cohen–Macaulay

## Main results

* `AlgebraicGeometry.Scheme.Hom.isCohenMacaulayAt_of_isGorensteinAt`: a morphism that is Gorenstein
  at a point is Cohen–Macaulay there.

## References

* [Stacks Project, Tag 0C06](https://stacks.math.columbia.edu/tag/0C06)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism with locally Noetherian fibres that is Gorenstein at a point is Cohen–Macaulay at
that point ([Stacks, Tag 0C06]). -/
theorem isCohenMacaulayAt_of_isGorensteinAt
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) {x : X} (h : IsGorensteinAt f hf x) :
    IsCohenMacaulayAt f hf x :=
  let := hf (f x)
  ⟨h.1, Dualizing.IsGorensteinLocalRing.isCohenMacaulayLocalRing _ h.2⟩

end AlgebraicGeometry.Scheme.Hom
