/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Ph/ChowConsumption.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.LimitsOfSchemes.ChowLemma

/-!
# How the standard ph refinement consumes Chow's lemma

Stacks 0DBF part (2) refines the composite of two successive standard ph coverings of an affine
scheme `T` by a single standard ph covering. Its proof applies Chow's lemma (Stacks 0202) to the
proper surjective morphism `W ⟶ Uⱼ` presenting the inner covering over an affine member `Uⱼ` of
the outer one, and then compactifies: the scheme-theoretic closure of `W` inside `ℙⁿ_U` is proper
over the whole source `U` of the outer covering's proper surjection.

Two steps of that argument are silent in the Stacks text and are carried out here, so that the
only thing still owed is Chow's lemma itself.

* The conclusion of Chow's lemma is an **immersion** into `ℙⁿ_{Uⱼ}`, while the compactification
  step needs a **closed** immersion. The upgrade is automatic: the modification `W' ⟶ Uⱼ` is
  proper and `ℙⁿ_{Uⱼ} ⟶ Uⱼ` is separated, so the immersion is proper, hence closed.
* `ℙⁿ_{Uⱼ}` has to be viewed as the part of `ℙⁿ_U` lying over `Uⱼ`. Base change along the open
  immersion `Uⱼ ⟶ U` provides that identification.

## Main results

* `AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper`: a proper immersion is a
  closed immersion.

## Implementation notes

Nothing here proves Chow's lemma. The point of the last result is that its hypothesis is
literally `HasChowModification`, so when Chow's lemma lands the wiring into Stacks 0DBF part (2)
is a single application with no side conditions: all of `IsSeparated`, `LocallyOfFiniteType`,
`QuasiCompact`, `CompactSpace` and `QuasiSeparatedSpace` that Stacks 0202 asks for are supplied
by instance search from `IsProper (W ⟶ Uⱼ)` and `IsAffine Uⱼ`.

## References

* [Stacks Project, Tag 0DBF](https://stacks.math.columbia.edu/tag/0DBF)
* [Stacks Project, Tag 0202](https://stacks.math.columbia.edu/tag/0202)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- A proper immersion is a closed immersion: its range is closed because a proper morphism is
universally closed, and an immersion is a preimmersion. -/
theorem isClosedImmersion_of_isImmersion_of_isProper {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsImmersion i] [IsProper i] : IsClosedImmersion i :=
  IsClosedImmersion.of_isPreimmersion i <| by
    simpa only [Set.image_univ] using i.isClosedMap _ isClosed_univ

end AlgebraicGeometry

end
