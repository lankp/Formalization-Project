/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/DimensionFunctionDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary

/-!
# Two dimension functions differ by a locally constant function (Stacks 02IB)

Let `X` be a locally Noetherian sober topological space and let `δ, δ' : X → ℤ` be dimension
functions on `X`, in the sense of `TopologicalSpace.DimensionFunction`: both drop strictly along
non-trivial specializations and drop by exactly one along immediate specializations. This file
proves that `δ - δ'` is locally constant.

The argument has two halves. The first is purely order-theoretic: `δ - δ'` is *constant along
specializations*. Along an immediate specialization both functions drop by exactly one, so the
difference is unchanged; a general specialization `x ⤳ y` is bridged by finitely many immediate
ones, and induction on the gap `δ x - δ y` (a natural number, since `δ` drops strictly) reduces
to that case. The second half is topological: around any point `x₀` of a Noetherian sober open
set `U` there is an open `V ∋ x₀` such that every `y ∈ V` has a *common generalization* with
`x₀`, namely the generic point of an irreducible component of `U` containing both. It is
obtained by deleting from `U` the finitely many irreducible components that miss `x₀`. Combining
the two halves, `δ y - δ' y = δ η - δ' η = δ x₀ - δ' x₀` for every `y ∈ V`.

Sobriety is Mathlib's `QuasiSober` together with `T0Space`, and `IsLocallyNoetherianSpace` is
the topological local Noetherian condition. Both, along with `DimensionFunction` and
`IsImmediateSpecialization`, are taken from
`Preliminaries.Topology.Dimension.DimensionFunctionCatenary` (tag 02IC) rather
than restated here, so that the two tags speak about literally the same notions.
-/

@[expose] public section

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Every non-trivial specialization `x ⤳ y` begins with an immediate one: there is a point `z`
such that `x ⤳ z` is an immediate specialization and `z ⤳ y`.

The proof is by induction on the gap `δ x - δ y`, which a dimension function makes a natural
number. Either `x ⤳ y` is already immediate, or some `z` with `x ⤳ z ⤳ y` differs from both
endpoints, and then the gap between `x` and `z` is strictly smaller. -/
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
    omega
  | succ k ih =>
    intro y' hspec' hne' hle
    by_cases himm : ∀ z : X, x ⤳ z → z ⤳ y' → z = x ∨ z = y'
    · exact ⟨y', ⟨hspec', hne', himm⟩, specializes_refl y'⟩
    · push Not at himm
      obtain ⟨v, hxv, hvy, hvx, hvy'⟩ := himm
      have hv_gap : (δ x - δ v).toNat ≤ k := by
        have h1 : δ v < δ x := δ.strictAnti_specializes hxv (Ne.symm hvx)
        have h2 : δ y' < δ v := δ.strictAnti_specializes hvy hvy'
        omega
      obtain ⟨z, hz_imm, hz_v⟩ := ih v hxv (Ne.symm hvx) hv_gap
      exact ⟨z, hz_imm, hz_v.trans hvy⟩

end TopologicalSpace
