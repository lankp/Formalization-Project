/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Ph/ChowConsumption.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.LimitsOfSchemes.ChowLemma

/-!
# Proper immersions

## Main results

* `AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper`: a proper immersion is a closed
  immersion.
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- A proper immersion is a closed immersion. -/
theorem isClosedImmersion_of_isImmersion_of_isProper {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsImmersion i] [IsProper i] : IsClosedImmersion i :=
  IsClosedImmersion.of_isPreimmersion i <| by
    simpa only [Set.image_univ] using i.isClosedMap _ isClosed_univ

end AlgebraicGeometry
