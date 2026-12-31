/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# Gorenstein schemes are Cohen–Macaulay

A Gorenstein scheme is locally Noetherian with Gorenstein local rings, and a Gorenstein local ring
is Cohen–Macaulay.  Hence a Gorenstein scheme is Cohen–Macaulay.

## Main results

* `AlgebraicGeometry.isCohenMacaulay_of_isGorenstein`: a Gorenstein scheme is Cohen–Macaulay.

## References

* [Stacks Project, Tag 0C00](https://stacks.math.columbia.edu/tag/0C00)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- **A Gorenstein scheme is Cohen–Macaulay** [Stacks, Tag 0C00]. -/
@[stacks 0C00]
theorem isCohenMacaulay_of_isGorenstein (X : Scheme.{u}) [IsGorenstein X] :
    IsCohenMacaulay X :=
  ((isCohenMacaulay_tfae_stalk X).out 2 1 rfl rfl).mp
    ⟨inferInstance, fun x ↦ ⟨inferInstance,
      Dualizing.IsGorensteinLocalRing.isCohenMacaulayLocalRing (X.presheaf.stalk x)
        (IsGorenstein.isGorensteinLocalRing x)⟩⟩

end AlgebraicGeometry

end
