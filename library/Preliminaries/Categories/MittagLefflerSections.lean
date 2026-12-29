/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/MittagLefflerSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.Types.Images

/-!
# A Mittag-Leffler system over `ℕᵒᵖ` with nonempty values has a section

Mathlib's `nonempty_sections_of_finite_cofiltered_system` needs each value finite. For a system
indexed by `ℕᵒᵖ` the Mittag-Leffler condition replaces finiteness: the eventual ranges form a
surjective tower, and a surjective tower over `ℕ` has a section.

Three ways of recognizing the condition are proved as well.

* `CategoryTheory.Functor.isMittagLeffler_of_surjective_natTrans`: it passes to a pointwise
  surjective image.
* `CategoryTheory.Functor.IsMittagLeffler.comp_type`: it survives postcomposition with an
  arbitrary functor of types. The condition is a family of inclusions of ranges, each of which is
  witnessed by a splitting of one map by the other — a function, not a morphism of systems — and
  a functor carries a splitting to a splitting.
* `CategoryTheory.Functor.isMittagLeffler_of_pretransitive`: a system of sets on which a
  Mittag-Leffler system acts transitively and compatibly with the transition maps inherits the
  condition. This is the condition for a system of *pseudo-torsors* which have a point at every
  level: each value is then a translate of the acting set, and the ranges of the transition maps
  are translates of the ranges in the acting system.

The second of these is applied to towers in a category: if isomorphisms descend along the
transition maps of a tower `A`, which are epimorphisms, then the sets of isomorphisms
`A_n ≅ B_n` form a system on which the automorphisms of `A` act transitively, so
`CategoryTheory.Functor.nonempty_natIso_of_isMittagLeffler_isoTower` upgrades isomorphisms at
every level to an isomorphism of towers.
-/

@[expose] public section

universe u u'

open CategoryTheory Limits

/-- A Mittag-Leffler functor `ℕᵒᵖ ⥤ Type u` with nonempty values has a nonempty set of
sections. -/
theorem nonempty_sections_of_isMittagLeffler {E : ℕᵒᵖ ⥤ Type u} (hML : E.IsMittagLeffler)
    (hne : ∀ i, Nonempty (E.obj i)) : Nonempty E.sections := by
  have : ∀ i, Nonempty (E.obj i) := hne
  have : ∀ i, Nonempty (E.toEventualRanges.obj i) :=
    fun i => E.toEventualRanges_nonempty hML i
  have hsurj : ∀ n : ℕ, Function.Surjective
      (E.toEventualRanges.map (homOfLE (Nat.le_succ n)).op) :=
    fun n => E.surjective_toEventualRanges hML _
  obtain ⟨s, -⟩ := Types.surjective_π_app_zero_of_surjective_map
    (limit.isLimit E.toEventualRanges) hsurj
      ((inferInstance : Nonempty (E.toEventualRanges.obj (Opposite.op 0))).some)
  exact ⟨E.toEventualRangesSectionsEquiv (Types.limitEquivSections _ s)⟩
