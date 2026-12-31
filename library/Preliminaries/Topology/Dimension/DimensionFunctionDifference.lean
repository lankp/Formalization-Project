/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/DimensionFunctionDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary

/-!
# Immediate specializations below a point

## Main results

* `TopologicalSpace.DimensionFunction.exists_isImmediateSpecialization`: on a space with a dimension
  function, a non-trivial specialization begins with an immediate one.

## References

* [Stacks Project, Tag 02IB](https://stacks.math.columbia.edu/tag/02IB)
-/

@[expose] public section

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- On a space with a dimension function, for every non-trivial specialization `x ⤳ y` there is a
point `z` such that `x ⤳ z` is an immediate specialization and `z ⤳ y`. -/
lemma DimensionFunction.exists_isImmediateSpecialization (δ : DimensionFunction X) {x y : X}
    (hspec : x ⤳ y) (hne : x ≠ y) : ∃ z : X, IsImmediateSpecialization x z ∧ z ⤳ y := by
  suffices h :
    ∀ (n : ℕ) (y' : X),
      x ⤳ y' → x ≠ y' → (δ x - δ y').toNat ≤ n → ∃ z : X, IsImmediateSpecialization x z ∧ z ⤳ y'
    from h _ y hspec hne le_rfl
  intro n
  induction n with
  | zero =>
    intro y' hspec' hne' hle
    have := δ.strictAnti_specializes hspec' hne'
    lia
  | succ k ih =>
    intro y' hspec' hne' hle
    by_cases himm : ∀ z : X, x ⤳ z → z ⤳ y' → z = x ∨ z = y'
    · exact ⟨y', ⟨hspec', hne', himm⟩, specializes_refl y'⟩
    · push Not at himm
      obtain ⟨v, hxv, hvy, hvx, hvy'⟩ := himm
      have hv_gap : (δ x - δ v).toNat ≤ k := by
        have h1 : δ v < δ x := δ.strictAnti_specializes hxv (Ne.symm hvx)
        have h2 : δ y' < δ v := δ.strictAnti_specializes hvy hvy'
        lia
      obtain ⟨z, hz_imm, hz_v⟩ := ih v hxv (Ne.symm hvx) hv_gap
      exact ⟨z, hz_imm, hz_v.trans hvy⟩

end TopologicalSpace
