/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCohenMacaulay
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Basic

/-!
# Gorenstein morphisms are Cohen--Macaulay

A Gorenstein morphism of schemes is a Cohen--Macaulay morphism: it is flat, and the local ring
of the fibre at each point of the source, being a Gorenstein local ring, is Cohen--Macaulay.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isCohenMacaulayAt_of_isGorensteinAt`: a morphism Gorenstein at a
  point is Cohen--Macaulay there.

## References

* [Stacks Project, Tag 0C06](https://stacks.math.columbia.edu/tag/0C06)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Stacks Project, Tag 0C06.** A morphism with locally Noetherian fibres that is Gorenstein
at a point of its source is Cohen--Macaulay at that point. -/
public theorem isCohenMacaulayAt_of_isGorensteinAt
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) {x : X} (h : IsGorensteinAt f hf x) :
    IsCohenMacaulayAt f hf x :=
  let := hf (f x)
  ⟨h.1, Dualizing.IsGorensteinLocalRing.isCohenMacaulayLocalRing _ h.2⟩

end AlgebraicGeometry.Scheme.Hom

end
