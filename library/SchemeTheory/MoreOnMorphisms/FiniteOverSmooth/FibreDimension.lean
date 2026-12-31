/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Bounded
import Preliminaries.SetTheory.ENat.WithBotNatCast

/-!
# The local dimension of a fibre is a natural number

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDimAt_fiber_eq_nat`: the local dimension of a fibre of a
  morphism locally of finite type at a point is finite.

## References

* [Stacks Project, Lemma 29.29.5 (Tag 0A3V)](https://stacks.math.columbia.edu/tag/0A3V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme of finite type over a field has a natural-number local dimension at each of its
points. -/
private theorem exists_topologicalKrullDimAt_eq_nat (Z : Scheme.{u}) (k : Type u) [Field k]
    (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g] (z : Z) :
    ∃ n : ℕ, topologicalKrullDimAt Z z = n := by
  obtain ⟨N, hN⟩ := exists_topologicalKrullDimAt_le Z k g z
  have htop : topologicalKrullDimAt Z z ≠ ⊤ := ne_top_of_le_ne_top (natCast_ne_top_withBot N) hN
  obtain ⟨⟨U, hzU, hU, hEq⟩, -⟩ := topologicalKrullDimAt_isLeast Z z
  have h0 : 0 ≤ topologicalKrullDimAt Z z := by
    rw [hEq]
    have : Nonempty (IrreducibleCloseds ↥U) :=
      ⟨⟨closure {⟨z, hzU⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  generalize hd : topologicalKrullDimAt Z z = d at h0 htop
  cases d with
  | bot => exact False.elim (by simp at h0)
  | coe d =>
    cases d with
    | top => exact False.elim (htop rfl)
    | coe n => exact ⟨n, by simp⟩

/-- The local dimension of the fibre of a locally finite-type morphism, at the point of the fibre
determined by a point of the source, is a natural number. -/
theorem exists_topologicalKrullDimAt_fiber_eq_nat {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    ∃ n : ℕ, topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    locallyOfFiniteType_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField (f x))) inferInstance
  exact exists_topologicalKrullDimAt_eq_nat (f.fiber (f x)) (S.residueField (f x))
    (f.fiberToSpecResidueField (f x)) (f.asFiber x)

end AlgebraicGeometry
