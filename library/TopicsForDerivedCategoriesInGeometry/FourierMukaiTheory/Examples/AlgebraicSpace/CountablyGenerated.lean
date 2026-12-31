/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CountablyGenerated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian

/-!
# Example: the structure sheaf is countably generated

The structure sheaf of a locally Noetherian algebraic space is an example of a countably generated
module.

## Main results

* `DCAG.Examples.isCountablyGenerated_structureSheaf`: the structure sheaf of a locally
  Noetherian algebraic space is countably generated.
-/

public section

universe u

namespace DCAG.Examples

open _root_.AlgebraicGeometry AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The structure sheaf of a locally Noetherian algebraic space is countably generated: it is
coherent, by AxiomMath's `AlgebraicGeometry.Space.isCoherent_structureSheaf` (Stacks, Tag 07UB). -/
theorem isCountablyGenerated_structureSheaf (X : AlgebraicSpaces B S hS)
    [Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)] :
    IsCountablyGenerated (SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :=
  .of_isCoherent (isCoherent_structureSheaf B S hS X.1 X.2)

end DCAG.Examples
