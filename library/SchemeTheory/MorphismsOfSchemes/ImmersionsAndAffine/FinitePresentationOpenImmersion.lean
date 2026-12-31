/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/FinitePresentationOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Open immersions of finite presentation

* `AlgebraicGeometry.finitePresentation_iff_quasiCompact_of_isOpenImmersion`: an open immersion is
  of finite presentation if and only if it is quasi-compact.

## References

* [Stacks Project, Tag 01TU](https://stacks.math.columbia.edu/tag/01TU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 01TU.** An open immersion is of finite presentation if and only if it is quasi-compact.
-/
@[stacks 01TU, ega "IV 1.6.2"]
theorem finitePresentation_iff_quasiCompact_of_isOpenImmersion
    {X S : Scheme.{u}} (f : X ⟶ S) [IsOpenImmersion f] :
    FinitePresentation f ↔ QuasiCompact f := ⟨(·.2.1), fun h => ⟨inferInstance, h, inferInstance⟩⟩

end AlgebraicGeometry
