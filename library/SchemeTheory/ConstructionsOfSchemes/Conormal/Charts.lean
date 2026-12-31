/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The coborder of the range of a closed immersion

The coborder of the range of a closed immersion is the whole scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Conormal

variable {Z X : Scheme.{u}}

/-- For a closed immersion the coborder of the range is everything. -/
theorem coborderRange_eq_top (i : Z ⟶ X) [IsClosedImmersion i] : i.coborderRange = ⊤ := by
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  change x ∈ coborder (Set.range i.base)
  rw [IsClosed.coborder_eq i.isClosedEmbedding.isClosed_range]
  trivial

end DCAG.Conormal

end
