/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NormalCone/Functoriality/AffineChartMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# An immersion is closed over the coborder of its range

Let `i : Z ⟶ X` be an immersion of schemes. Over every open contained in the coborder of the range
of `i`, the largest open in which the range is closed, `i` is a closed immersion.

## Main results

* `AlgebraicGeometry.isClosedImmersion_resLE_of_le_coborderRange`: an immersion restricts to a
  closed immersion over any open contained in the coborder of its range
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens

universe u

namespace AlgebraicGeometry

/-- An immersion restricts to a closed immersion over any open contained in the coborder of its
range. -/
lemma isClosedImmersion_resLE_of_le_coborderRange {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (hU : U ≤ i.coborderRange) :
    IsClosedImmersion (i.resLE U (i ⁻¹ᵁ U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  apply IsClosedImmersion.of_isPreimmersion
  rw [morphismRestrict_base]
  convert! (isClosed_preimage_val_coborder (s := Set.range i)).preimage
    (continuous_inclusion hU) using 1
  ext z
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.val, congrArg Subtype.val hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨w, by change i w ∈ U; rw [hw]; exact z.property⟩, Subtype.ext hw⟩

end AlgebraicGeometry

end
