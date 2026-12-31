/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic

/-!
# Base change of finite locally free morphisms

* `DCAG.Morphisms.isFiniteLocallyFree_isStableUnderBaseChange`: a base change of a finite locally
  free morphism is finite locally free.

## References

* [Stacks Project, Tag 02KD](https://stacks.math.columbia.edu/tag/02KD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Morphisms

/-- **Stacks 02KD.** A base change of a finite locally free morphism is finite locally free. -/
@[stacks 02KD,
  stacks 02WF "finite locally free"]
instance isFiniteLocallyFree_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsFiniteLocallyFree : MorphismProperty Scheme.{u}) := by
  refine ⟨?_⟩
  intro X Y Y' S f g f' g' hpb hg
  obtain ⟨hfin, hflat, hlfp⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp hg
  refine (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g').mpr
    ⟨?_, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hfin
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hflat
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hlfp

end DCAG.Morphisms

end
