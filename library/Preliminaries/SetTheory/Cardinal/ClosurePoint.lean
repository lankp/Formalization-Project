/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/SetTheory/Cardinal/ClosurePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Strong limit cardinals closed under a function

## Main results

* `Cardinal.exists_isStrongPrelimit_gt_forall_lt_cof_eq`: above every cardinal there is a strong
  limit cardinal of given cofinality that is closed under a given function.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J), the proof
-/

@[expose] public section

open Ordinal Order

universe u

namespace Cardinal

/-- There is a normal function `h` on ordinals such that `μ₀` and the values of `f` on the cardinals
up to `ℶ_ (h o)` lie below `ℶ_ (h (o + 1))`. -/
private theorem exists_isNormal_forall_lt_beth (f : Cardinal.{u} → Cardinal.{u})
    (μ₀ : Cardinal.{u}) :
    ∃ h : Ordinal.{u} → Ordinal.{u}, IsNormal h ∧
      ∀ o, ∀ μ ≤ ℶ_ (h o), max μ₀ (f μ) < ℶ_ (h (o + 1)) := by
  let g : Ordinal.{u} → Ordinal.{u} := fun x ↦
    (succ (max μ₀ (⨆ μ : Set.Iic (ℶ_ x), f μ))).ord
  refine ⟨deriv g, isNormal_deriv g, fun o μ hμ ↦ ?_⟩
  have hb : BddAbove (Set.range fun μ : Set.Iic (ℶ_ (deriv g o + 1)) ↦ f μ) :=
    bddAbove_of_small
  have h1 : max μ₀ (f μ) ≤ max μ₀ (⨆ μ : Set.Iic (ℶ_ (deriv g o + 1)), f μ) :=
    max_le_max le_rfl (le_ciSup (f := fun μ : Set.Iic (ℶ_ (deriv g o + 1)) ↦ f μ) hb
      ⟨μ, hμ.trans (beth_mono le_self_add)⟩)
  have h2 : g (deriv g o + 1) ≤ deriv g (o + 1) := by
    simpa [deriv_add_one] using iterate_le_nfp g (deriv g o + 1) 1
  calc max μ₀ (f μ) < succ (max μ₀ (⨆ μ : Set.Iic (ℶ_ (deriv g o + 1)), f μ)) :=
        lt_succ_of_le h1
    _ ≤ ℶ_ (g (deriv g o + 1)) := le_beth_ord _
    _ ≤ ℶ_ (deriv g (o + 1)) := beth_mono h2

/-- Let `f` be a function on cardinals, `μ₀` a cardinal and `c` a regular cardinal. There is a
strong limit cardinal `κ > μ₀` of cofinality `c` with `f μ < κ` for all `μ < κ`. It is the
supremum of a strictly increasing family of smaller cardinals indexed by the ordinals below `c`.
-/
theorem exists_isStrongPrelimit_gt_forall_lt_cof_eq (f : Cardinal.{u} → Cardinal.{u})
    (μ₀ : Cardinal.{u}) {c : Cardinal.{u}} (hc : c.IsRegular) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsStrongPrelimit κ ∧ κ.ord.cof = c ∧ (∀ μ < κ, f μ < κ) ∧
      ∃ g : Set.Iio c.ord → Cardinal.{u}, StrictMono g ∧ (∀ a, g a < κ) ∧
        ∀ μ < κ, ∃ a, μ < g a := by
  obtain ⟨h, hh, key⟩ := exists_isNormal_forall_lt_beth f μ₀
  have hlim : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have hN : IsNormal fun o ↦ (ℶ_ (h o)).ord := (isNormal_ord.comp isNormal_beth).comp hh
  have hle : ∀ o < c.ord, ℶ_ (h (o + 1)) ≤ ℶ_ (h c.ord) := fun o ho ↦
    beth_mono (hh.monotone (hlim.add_one_lt ho).le)
  refine ⟨ℶ_ (h c.ord), ?_, ?_, ?_, fun μ hμ ↦ ?_, fun a ↦ ℶ_ (h a), ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans_lt ((key 0 0 zero_le).trans_le (hle 0 hlim.bot_lt))
  · exact (isStrongLimit_beth.mpr (hh.map_isSuccLimit hlim).isSuccPrelimit).isStrongPrelimit
  · rw [cof_map_of_isNormal hN hlim, hc.cof_ord]
  · obtain ⟨o, ho, hμo⟩ := (hN.lt_iff_exists_lt hlim).1 (ord_lt_ord.2 hμ)
    exact (le_max_right _ _).trans_lt ((key o μ (ord_lt_ord.1 hμo).le).trans_le (hle o ho))
  · exact fun a b hab ↦ beth_strictMono (hh.strictMono hab)
  · exact fun a ↦ beth_strictMono (hh.strictMono a.2)
  · intro μ hμ
    obtain ⟨o, ho, hμo⟩ := (hN.lt_iff_exists_lt hlim).1 (ord_lt_ord.2 hμ)
    exact ⟨⟨o, ho⟩, ord_lt_ord.1 hμo⟩

end Cardinal
