/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Tags.StacksAttribute

/-!
# The affine charts of an immersion

Let `i : Z ⟶ X` be an immersion of schemes. The affine opens `U` of `X` contained in
`i.coborderRange` are exactly those over which `i` restricts to a closed immersion
(`AlgebraicGeometry.isClosedImmersion_resLE_of_le_coborderRange`), and they are the opens over
which the conormal sheaf and the conormal algebra of `i` have their affine-local descriptions by
the powers of a kernel ideal. For such a description to determine a morphism of sheaves on `Z`
the preimages `i ⁻¹ᵁ U` must cover `Z` finely enough, and they do: they form a *basis* of the
topology of `Z`.

## Implementation notes

The charts are indexed by the subtype `ConormalChart i` rather than by a predicate on
`X.affineOpens`, so that the family of their preimages is a function out of a type and can be fed
to the basis API, which works with `Set.range`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Conormal

variable {Z X : Scheme.{u}}

/-- **For a closed immersion the coborder of the range is everything**, the range being closed. -/
theorem coborderRange_eq_top (i : Z ⟶ X) [IsClosedImmersion i] : i.coborderRange = ⊤ := by
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  change x ∈ coborder (Set.range i.base)
  rw [IsClosed.coborder_eq i.isClosedEmbedding.isClosed_range]
  trivial

end DCAG.Conormal

end
