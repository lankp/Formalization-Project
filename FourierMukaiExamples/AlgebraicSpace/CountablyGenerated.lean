/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.CountablyGenerated
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStructureSheaf

/-!
# Example: the structure sheaf is countably generated

The structure sheaf of a locally Noetherian algebraic space is an example of a countably generated
module.

## Main results

* `FourierMukai.Examples.isCountablyGenerated_structureSheaf`: the structure sheaf of a locally
  Noetherian algebraic space is countably generated.
-/

universe u

namespace FourierMukai.Examples

open AlgebraicGeometry AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The structure sheaf of a locally Noetherian algebraic space is countably generated: it is
coherent, by AxiomMath's `AlgebraicGeometry.Space.isCoherent_structureSheaf` (Stacks, Tag 07UB). -/
theorem isCountablyGenerated_structureSheaf (X : AlgebraicSpaces B S hS)
    [Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)] :
    IsCountablyGenerated (SheafOfModules.unit
      (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :=
  .of_isCoherent (isCoherent_structureSheaf B S hS X.1 X.2)

end FourierMukai.Examples
