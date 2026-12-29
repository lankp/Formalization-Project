/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/AlgClosedField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSections
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSeparableSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite locally free morphisms and rational points over an algebraically closed field

## Main results

* `DCAG.Morphisms.surjective_of_isFiniteLocallyFreeOfRank`: a finite locally free morphism of
  positive rank is surjective.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 03RP](https://stacks.math.columbia.edu/tag/03RP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Morphisms

/-- A finite locally free morphism of positive rank is surjective. -/
theorem surjective_of_isFiniteLocallyFreeOfRank {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ)
    (hr : r ≠ 0) [IsFiniteLocallyFreeOfRank f r] : Surjective f := by
  obtain ⟨hfin, hflat, hlfp⟩ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    f).mp (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r)
  have h := (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f r).mp ‹_›
  exact (Scheme.Hom.one_le_finrank_iff_surjective f).mp fun s => by
    simpa [h s] using Nat.one_le_iff_ne_zero.mpr hr

end DCAG.Morphisms

end
