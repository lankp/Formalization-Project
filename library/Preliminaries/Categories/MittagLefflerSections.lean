/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/MittagLefflerSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.Types.Images

/-!
# Sections of a Mittag-Leffler system of sets over `ℕᵒᵖ`

Mathlib's `nonempty_sections_of_finite_cofiltered_system` needs finite values. For a system over
`ℕᵒᵖ` the Mittag-Leffler condition is enough. -/

@[expose] public section

universe u u'

open CategoryTheory Limits

/-- A Mittag-Leffler functor `ℕᵒᵖ ⥤ Type u` with nonempty values has a nonempty set of
sections. -/
theorem nonempty_sections_of_isMittagLeffler {E : ℕᵒᵖ ⥤ Type u} (hML : E.IsMittagLeffler)
    (hne : ∀ i, Nonempty (E.obj i)) : Nonempty E.sections := by
  have : ∀ i, Nonempty (E.obj i) := hne
  have : ∀ i, Nonempty (E.toEventualRanges.obj i) :=
    fun i ↦ E.toEventualRanges_nonempty hML i
  have hsurj : ∀ n : ℕ, Function.Surjective
      (E.toEventualRanges.map (homOfLE (Nat.le_succ n)).op) :=
    fun n ↦ E.surjective_toEventualRanges hML _
  obtain ⟨s, -⟩ := Types.surjective_π_app_zero_of_surjective_map
    (limit.isLimit E.toEventualRanges) hsurj
      ((inferInstance : Nonempty (E.toEventualRanges.obj (Opposite.op 0))).some)
  exact ⟨E.toEventualRangesSectionsEquiv (Types.limitEquivSections _ s)⟩
