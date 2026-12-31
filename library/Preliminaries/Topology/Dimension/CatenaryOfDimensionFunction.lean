/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/CatenaryOfDimensionFunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs

/-!
# Sober spaces with a dimension function are catenary

A sober space with a dimension function `δ` is catenary, and the codimension of `closure {y}` in
`closure {x}` along a specialization `x ⤳ y` is `δ x - δ y`.

## Main definitions

* `IsDimensionFunctionForCatenary`: a function `X → ℤ` that drops strictly along non-trivial
  specializations and by exactly one along immediate ones.

## Main results

* `topCodim_closureSingleton_eq`: the codimension of `closure {y}` in `closure {x}`.
* `isCatenarySpace_of_isDimensionFunction`: a sober space with a dimension function is catenary.
* `isCatenarySpace_and_topCodim_eq_of_isDimensionFunction`: both.

## References

* [Stacks Project, Tag 02IA](https://stacks.math.columbia.edu/tag/02IA)
-/

@[expose] public section

open TopologicalSpace TopologicalSpace.IrreducibleCloseds IrreducibleClosedsCodim

/-! ### Chains in an ordered set with a rank -/

section Order

variable {P : Type*} [PartialOrder P] {d : P → ℤ}

/-- A strictly monotone function to `ℤ` grows along a chain by at least the length of the chain. -/
lemma LTSeries.length_le_sub_of_strictMono (hd : StrictMono d) (p : LTSeries P) :
    (p.length : ℤ) ≤ d p.last - d p.head := by
  suffices h : ∀ i : Fin (p.length + 1), ((i : ℕ) : ℤ) ≤ d (p i) - d p.head from h (Fin.last _)
  refine Fin.induction (by simp [RelSeries.head]) fun i hi ↦ ?_
  have := hd (p.step i)
  simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢
  lia

/-- A function to `ℤ` that grows by one from an element to each that covers it grows by the length
along a maximal chain. -/
lemma LTSeries.length_eq_sub_of_covBy (hc : ∀ a b, a ⋖ b → d b = d a + 1) (p : LTSeries P)
    (hp : ∀ i : Fin p.length, p i.castSucc ⋖ p i.succ) : (p.length : ℤ) = d p.last - d p.head := by
  suffices h : ∀ i : Fin (p.length + 1), ((i : ℕ) : ℤ) = d (p i) - d p.head from h (Fin.last _)
  refine Fin.induction (by simp [RelSeries.head]) fun i hi ↦ ?_
  have := hc _ _ (hp i)
  simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢
  lia

/-- If a strictly monotone function to `ℤ` grows by one from an element to each that covers it,
there is a chain from `a` to `b` whose length is its growth from `a` to `b`. -/
lemma exists_ltSeries_length_eq_sub (hd : StrictMono d) (hc : ∀ a b, a ⋖ b → d b = d a + 1)
    {a b : P} (hab : a ≤ b) :
    ∃ p : LTSeries P, p.head = a ∧ p.last = b ∧ (p.length : ℤ) = d b - d a := by
  induction hn : (d b - d a).toNat using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    obtain rfl | hlt := hab.eq_or_lt
    · exact ⟨RelSeries.singleton _ a, rfl, rfl, by simp⟩
    by_cases hcov : a ⋖ b
    · exact ⟨(RelSeries.singleton _ a).snoc b hlt, RelSeries.head_snoc ..,
        RelSeries.last_snoc .., by
        exact (by lia : (1 : ℤ) = d a + 1 - d a).trans (by rw [hc a b hcov])⟩
    · obtain ⟨c, hac, hcb⟩ := (not_covBy_iff hlt).mp hcov
      have h₁ := hd hac
      have h₂ := hd hcb
      obtain ⟨p, hp, hp', hpl⟩ := ih _ (by lia) hac.le rfl
      obtain ⟨q, hq, hq', hql⟩ := ih _ (by lia) hcb.le rfl
      refine ⟨p.smash q (hp'.trans hq.symm), by simpa, by simpa, ?_⟩
      simp only [RelSeries.smash_length, Nat.cast_add]
      lia

end Order

variable {X : Type*} [TopologicalSpace X]

/-- A dimension function on `X`: `δ` drops strictly along non-trivial specializations and by exactly
one along immediate specializations. -/
@[sga "6 X 1.6"]
structure IsDimensionFunctionForCatenary (δ : X → ℤ) : Prop where
  strict_spec : ∀ ⦃x y : X⦄, x ⤳ y → x ≠ y → δ y < δ x
  immediate : ∀ ⦃x y : X⦄, TopologicalSpace.IsImmediateSpecialization x y → δ x = δ y + 1

/-- The generic point of the closure of a point is the point. -/
lemma TopologicalSpace.IrreducibleCloseds.genericPoint_closureSingleton [QuasiSober X] [T0Space X]
    (x : X) : (closureSingleton x).isIrreducible.genericPoint = x :=
  IsGenericPoint.eq ((closureSingleton x).isIrreducible.closure_genericPoint isClosed_closure)
    isGenericPoint_closure

/-- A dimension function satisfies `IsDimensionFunctionForCatenary`. -/
lemma TopologicalSpace.DimensionFunction.isDimensionFunctionForCatenary (δ : DimensionFunction X) :
    IsDimensionFunctionForCatenary δ :=
  ⟨fun _ _ hxy hne ↦ δ.strictAnti_specializes hxy hne, fun _ _ hxy ↦ δ.step_immediate hxy⟩

namespace IsDimensionFunctionForCatenary

variable [QuasiSober X] {δ : X → ℤ} (hδ : IsDimensionFunctionForCatenary δ)
include hδ

/-- The value of a dimension function at the generic point of an irreducible closed subset grows
strictly with the subset. -/
lemma strictMono_genericPoint :
    StrictMono fun Z : IrreducibleCloseds X ↦ δ Z.isIrreducible.genericPoint := by
  intro Z W h
  have hZ := Z.isIrreducible.closure_genericPoint Z.isClosed
  have hW := W.isIrreducible.closure_genericPoint W.isClosed
  refine hδ.strict_spec (specializes_iff_closure_subset.mpr (by rw [hZ, hW]; exact h.le))
    fun he ↦ h.ne ?_
  exact IrreducibleCloseds.ext (by rw [← hZ, ← hW, he])

variable [T0Space X]

/-- The value of a dimension function at the generic point grows by one from an irreducible closed
subset to each that covers it. -/
lemma genericPoint_eq_add_one_of_covBy {Z W : IrreducibleCloseds X} (h : Z ⋖ W) :
    δ W.isIrreducible.genericPoint = δ Z.isIrreducible.genericPoint + 1 := by
  have key (V : IrreducibleCloseds X) (z : X) :
      (V.isIrreducible.genericPoint ⤳ z ↔ closureSingleton z ≤ V) ∧
        (z ⤳ V.isIrreducible.genericPoint ↔ V ≤ closureSingleton z) := by
    simp only [specializes_iff_closure_subset, V.isIrreducible.closure_genericPoint V.isClosed]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hgen (V : IrreducibleCloseds X) : closureSingleton V.isIrreducible.genericPoint = V :=
    IrreducibleCloseds.ext (V.isIrreducible.closure_genericPoint V.isClosed)
  refine hδ.immediate ⟨((key W _).1).mpr ((hgen Z).trans_le h.le), fun he ↦ h.ne ?_,
    fun z hWz hzZ ↦ ?_⟩
  · rw [← hgen Z, ← he, hgen]
  · refine (h.eq_or_eq ((key Z z).2.mp hzZ) ((key W z).1.mp hWz)).symm.imp ?_ ?_ <;>
      · rintro rfl
        exact (genericPoint_closureSingleton z).symm

end IsDimensionFunctionForCatenary

open IsDimensionFunctionForCatenary

/-- In a sober space with a dimension function `δ`, the codimension of `Y` in `Z` is the difference
of the values of `δ` at the generic points. -/
lemma topCodim_eq_sub_genericPoint [QuasiSober X] [T0Space X] {δ : X → ℤ}
    (hδ : IsDimensionFunctionForCatenary δ)
    {Y Z : IrreducibleCloseds X} (h : Y ≤ Z) :
    topCodim Y Z =
      ((δ Z.isIrreducible.genericPoint - δ Y.isIrreducible.genericPoint).toNat : ℕ∞) := by
  refine le_antisymm (topCodim_le_iff.mpr ?_) ?_
  · rintro p rfl rfl
    have := p.length_le_sub_of_strictMono hδ.strictMono_genericPoint
    exact_mod_cast (by lia : p.length ≤ _)
  · obtain ⟨p, hp, hp', hl⟩ := exists_ltSeries_length_eq_sub hδ.strictMono_genericPoint
      (fun _ _ ↦ hδ.genericPoint_eq_add_one_of_covBy) h
    rw [← hl, Int.toNat_natCast]
    exact length_le_topCodim Y Z p hp hp'

/-- The codimension of `closure {y}` in `closure {x}` along a specialization `x ⤳ y` is `δ x - δ y`.
-/
lemma topCodim_closureSingleton_eq (hSober : IsSoberSpace X)
    (δ : X → ℤ) (hδ : IsDimensionFunctionForCatenary δ) (x y : X) (hxy : x ⤳ y) :
    topCodim (closureSingleton y) (closureSingleton x) = ((δ x - δ y).toNat : ℕ∞) := by
  obtain ⟨_, _⟩ := isSoberSpace_iff_t0Space_and_quasiSober.mp hSober
  rw [topCodim_eq_sub_genericPoint hδ (specializes_iff_closure_subset.mp hxy)]
  simp only [genericPoint_closureSingleton]

/-- A sober space with a dimension function is catenary. -/
@[sga "6 X 1.6" "more general"]
lemma isCatenarySpace_of_isDimensionFunction (hSober : IsSoberSpace X) (δ : X → ℤ)
    (hδ : IsDimensionFunctionForCatenary δ) : IsCatenarySpace X := by
  obtain ⟨_, _⟩ := isSoberSpace_iff_t0Space_and_quasiSober.mp hSober
  intro Y Z h
  rw [topCodim_eq_sub_genericPoint hδ h]
  refine ⟨ENat.natCast_ne_top _, ?_⟩
  rintro p ⟨rfl, rfl, hp⟩
  have := p.length_eq_sub_of_covBy (fun _ _ ↦ hδ.genericPoint_eq_add_one_of_covBy) hp
  exact_mod_cast (by lia : p.length = _)

/-- A sober topological space `X` admitting a dimension function `δ` is catenary, and for every
specialization `x ⤳ y` we have `codim(closure {y}, closure {x}) = δ x - δ y`. -/
@[stacks 02IA]
theorem isCatenarySpace_and_topCodim_eq_of_isDimensionFunction (X : Type*) [TopologicalSpace X]
    (hSober : IsSoberSpace X) (δ : X → ℤ) (hδ : IsDimensionFunctionForCatenary δ) :
    IsCatenarySpace X ∧
      ∀ x y : X, x ⤳ y →
        topCodim (closureSingleton y) (closureSingleton x) = ((δ x - δ y).toNat : ℕ∞) :=
  ⟨isCatenarySpace_of_isDimensionFunction hSober δ hδ, topCodim_closureSingleton_eq hSober δ hδ⟩
