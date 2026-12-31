/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/OpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.MorphismsOfSchemes.Syntomic.RingHomProperty

/-!
# Open immersions are syntomic

* `AlgebraicGeometry.syntomic_of_isOpenImmersion`: an open immersion is syntomic.

## References

* [Stacks Project, Tag 01UJ](https://stacks.math.columbia.edu/tag/01UJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 01UJ.** An open immersion is syntomic. -/
@[stacks 01UJ]
lemma syntomic_of_isOpenImmersion {X S : Scheme.{u}} (f : X ⟶ S)
    [IsOpenImmersion f] : Syntomic f :=
  HasRingHomProperty.of_isOpenImmersion (P := @Syntomic) (Q := @RingHom.Syntomic) (f := f)
    RingHom.syntomic_containsIdentities

end AlgebraicGeometry
