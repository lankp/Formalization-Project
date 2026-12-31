/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/GenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Fibre dimension and specialization

* `AlgebraicGeometry.fiberDimensionAt_le_of_specializes`: for a morphism locally of finite type and
  a specialization `η ⤳ x`, the local dimension at `η` of the fibre through `η` is at most the local
  dimension at `x` of the fibre through `x`.

## References

* [Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A quantity below every natural number that bounds the local dimension at a point is at most the
local dimension. -/
private theorem le_topologicalKrullDimAt_of_forall_nat {Y : Type*} [TopologicalSpace Y]
    (y : Y) {a : WithBot ℕ∞} (H : ∀ n : ℕ, topologicalKrullDimAt Y y ≤ n → a ≤ n) :
    a ≤ topologicalKrullDimAt Y y := by
  rcases eq_or_ne (topologicalKrullDimAt Y y) ⊤ with hne | hne
  · simp [hne]
  obtain ⟨⟨U, hyU, hU, hdU⟩, -⟩ := topologicalKrullDimAt_isLeast Y y
  have : Nonempty (IrreducibleCloseds ↥U) :=
    ⟨⟨closure {(⟨y, hyU⟩ : ↥U)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDimAt Y y := hdU ▸ Order.krullDim_nonneg
  have hbot : topologicalKrullDimAt Y y ≠ ⊥ := fun hb => by rw [hb] at h0; simp at h0
  obtain ⟨a', ha⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have ha' : a' ≠ ⊤ := by rintro rfl; exact hne (by simpa using ha.symm)
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha'
  rw [← ha]
  exact H n ha.ge

/-- Let `f` be locally of finite type and `η ⤳ x`. The local dimension at `η` of the fibre through
`η` is at most the local dimension at `x` of the fibre through `x`. -/
public theorem fiberDimensionAt_le_of_specializes {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] {η x : X} (hηx : η ⤳ x) :
    topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) ≤
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  exact le_topologicalKrullDimAt_of_forall_nat _ fun n hn ↦
    hηx.mem_open (isOpen_setOf_fiberDimensionAt_le f n) hn

end AlgebraicGeometry

end
