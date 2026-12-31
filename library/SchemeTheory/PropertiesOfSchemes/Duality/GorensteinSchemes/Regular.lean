/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Regular schemes are Gorenstein

## Main results

* `AlgebraicGeometry.isGorenstein_of_isRegular`

## References

* [Stacks Project, Tag 0DWG](https://stacks.math.columbia.edu/tag/0DWG)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- A regular scheme is Gorenstein. -/
@[stacks 0DWG]
theorem isGorenstein_of_isRegular (X : Scheme.{u}) (hX : IsRegular X) :
    IsGorenstein X := by
  obtain ⟨hN, hreg⟩ := ((isRegular_tfae X).out 1 2).mp hX
  refine { toIsLocallyNoetherian := hN, isGorensteinLocalRing := fun x ↦ ?_ }
  let : IsRegularLocalRing (X.presheaf.stalk x) := hreg x
  exact Dualizing.IsRegularLocalRing.isGorensteinLocalRing _

end AlgebraicGeometry
