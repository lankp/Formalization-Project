/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.MorphismsOfSchemes.Syntomic.RingHomProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Base change of syntomic morphisms

* `AlgebraicGeometry.syntomic_isStableUnderBaseChange`: a base change of a syntomic morphism is
  syntomic.

## References

* [Stacks Project, Tag 01UI](https://stacks.math.columbia.edu/tag/01UI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 01UI.** A base change of a syntomic morphism is syntomic. -/
@[stacks 01UI,
  stacks 02WF "syntomic"]
instance syntomic_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange (@Syntomic : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.isStableUnderBaseChange RingHom.syntomic_isStableUnderBaseChange

end AlgebraicGeometry
