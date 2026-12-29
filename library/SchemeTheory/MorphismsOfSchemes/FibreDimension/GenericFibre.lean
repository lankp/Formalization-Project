/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/GenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# The generic fibre has the smallest local dimension

Let `f : X ⟶ S` be a dominant morphism locally of finite type between irreducible schemes, and
let `η` be the generic point of `S`. Every fibre of `f` has local dimension at least `dim X_η` at
every point, and a fibre `X_s` whose dimension is at most that of the generic fibre has local
dimension exactly `dim X_η` at every one of its points.

For any morphism locally of finite type, the local dimension of the fibre through a point only
grows when the point is specialized. The two fibres compared are in general distinct, so this is
not the monotonicity of the local dimension of a single space along a specialization.

## Main results

* `AlgebraicGeometry.fiberDimensionAt_le_of_specializes`: without any irreducibility or dominance
  hypothesis, the local dimension of the fibre through a point only grows when the point is
  specialized.

## Implementation notes

The generic point of an irreducible scheme is Mathlib's `genericPoint`, available because a
scheme is sober. A point of the fibre over `f x` corresponding to `x : X` is
`Scheme.Hom.asFiber x`, and the identification of `f.fiber s` with the set-theoretic preimage is
`Scheme.Hom.fiberHomeo`. The residue field at a point is `Scheme.residueField` and the structure
morphism of a fibre is `Scheme.Hom.fiberToSpecResidueField`.

## References

* [Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 053R](https://stacks.math.columbia.edu/tag/053R)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A quantity bounded by every natural number bounding the local dimension at a point is bounded
by that local dimension. -/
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

/-- The local dimension of the fibre through a point only grows when the point is specialized: if
`η ⤳ x` then the fibre through `η` has local dimension at `η` at most the local dimension at `x`
of the fibre through `x`. -/
public theorem fiberDimensionAt_le_of_specializes {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] {η x : X} (hηx : η ⤳ x) :
    topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) ≤
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  exact le_topologicalKrullDimAt_of_forall_nat _ fun n hn ↦
    hηx.mem_open (isOpen_setOf_fiberDimensionAt_le f n) hn

end AlgebraicGeometry

end
