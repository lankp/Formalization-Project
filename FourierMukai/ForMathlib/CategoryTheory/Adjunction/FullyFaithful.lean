/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Invertibility of the unit does not depend on the adjunction

For two adjunctions `h h' : L ⊣ R` between the same functors, the unit of `h` is an isomorphism
if and only if the unit of `h'` is, and likewise for the counits: both conditions say that `L`
(respectively `R`) is fully faithful.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_iff_of_adjunction`
* `CategoryTheory.Adjunction.isIso_counit_iff_of_adjunction`

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

/-- **Remark C.5** (`cmp:rem:enhanced`), the criterion for full faithfulness: for two adjunctions
`h h' : L ⊣ R`, the unit of `h` is an isomorphism if and only if the unit of `h'` is.  Both say
that `L` is fully faithful (Mathlib's `Adjunction.fullyFaithfulLOfIsIsoUnit` and
`Adjunction.unit_isIso_of_L_fully_faithful`).

Source statement: "By Lemma C.1 (2), changing the adjunction data preserves the cones of its unit
and counit up to isomorphism.  Hence, the criteria for full faithfulness and equivalence, as well
as Theorem 12.3, are independent of this choice."  The statement here is the independence of the
criteria; Theorem 12.3 is not part of it. -/
@[paper GL26 "cmp:rem:enhanced" "criteria independent, unit"]
theorem isIso_unit_iff_of_adjunction (h h' : L ⊣ R) : IsIso h.unit ↔ IsIso h'.unit := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := h.fullyFaithfulLOfIsIsoUnit.full
    have := h.fullyFaithfulLOfIsIsoUnit.faithful
    infer_instance
  · have := h'.fullyFaithfulLOfIsIsoUnit.full
    have := h'.fullyFaithfulLOfIsIsoUnit.faithful
    infer_instance

/-- **Remark C.5** (`cmp:rem:enhanced`), the criterion for the right adjoint: for two adjunctions
`h h' : L ⊣ R`, the counit of `h` is an isomorphism if and only if the counit of `h'` is.  Both
say that `R` is fully faithful (Mathlib's `Adjunction.fullyFaithfulROfIsIsoCounit` and
`Adjunction.counit_isIso_of_R_fully_faithful`). -/
@[paper GL26 "cmp:rem:enhanced" "criteria independent, counit"]
theorem isIso_counit_iff_of_adjunction (h h' : L ⊣ R) : IsIso h.counit ↔ IsIso h'.counit := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := h.fullyFaithfulROfIsIsoCounit.full
    have := h.fullyFaithfulROfIsIsoCounit.faithful
    infer_instance
  · have := h'.fullyFaithfulROfIsIsoCounit.full
    have := h'.fullyFaithfulROfIsIsoCounit.faithful
    infer_instance

end CategoryTheory.Adjunction
