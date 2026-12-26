/-
This file is part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316,
released under Apache 2.0 license as described in the file LICENSE.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Strong limit cardinals closed under a function

For every function `f` on cardinals and every cardinal `μ₀` there is a strong limit cardinal
`κ > μ₀` of uncountable cofinality such that `f μ < κ` for every `μ < κ`. This is the cardinal
form of the transfinite construction in the proof of Stacks 000J, which closes an ordinal under
finitely many operations by an induction of length `ω₁`.

The witness is `ℶ_ (deriv g ω₁)` for a suitable `g`: since `Ordinal.deriv g` is a normal function
with `g (deriv g o + 1) ≤ deriv g (o + 1)`, every stage of the beth hierarchy along it bounds `f` on
the previous stage, and the cofinality of the supremum of an `ω₁`-indexed normal sequence is `ℵ₁`.

## Main results

* `Cardinal.exists_isStrongPrelimit_gt_forall_lt`: the closure point described above.
* `Cardinal.exists_isStrongPrelimit_gt_forall_lt_cof_eq`,
  `Cardinal.exists_isStrongPrelimit_gt_forall_lt_cof_eq_aleph_one`: the same closure point, of a
  prescribed regular cofinality, with a cofinal family indexed by the ordinals below it.
-/

@[expose] public section

open Ordinal Order

universe u

namespace Cardinal

/-- For every function `f` on cardinals, every cardinal `μ₀` and every regular cardinal `c` there
is a strong limit cardinal `κ > μ₀` of cofinality `c` such that `f μ < κ` for every `μ < κ`,
together with a strictly increasing family of cardinals below `κ`, indexed by the ordinals below
`c`, whose values are cofinal in `κ`. -/
theorem exists_isStrongPrelimit_gt_forall_lt_cof_eq (f : Cardinal.{u} → Cardinal.{u})
    (μ₀ : Cardinal.{u}) {c : Cardinal.{u}} (hc : c.IsRegular) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsStrongPrelimit κ ∧ κ.ord.cof = c ∧ (∀ μ < κ, f μ < κ) ∧
      ∃ g : Set.Iio c.ord → Cardinal.{u}, StrictMono g ∧ (∀ a, g a < κ) ∧
        ∀ μ < κ, ∃ a, μ < g a := by
  let g : Ordinal.{u} → Ordinal.{u} := fun x =>
    (succ (max μ₀ (⨆ μ : Set.Iic (ℶ_ x), f μ))).ord
  let h := deriv g
  have hh : IsNormal h := isNormal_deriv g
  have hlim : IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  have hN : IsNormal fun o => (ℶ_ (h o)).ord := (isNormal_ord.comp isNormal_beth).comp hh
  have key : ∀ o, ∀ μ ≤ ℶ_ (h o), max μ₀ (f μ) < ℶ_ (h (o + 1)) := by
    intro o μ hμ
    have hb : BddAbove (Set.range fun μ : Set.Iic (ℶ_ (h o + 1)) => f μ) :=
      bddAbove_of_small
    have h1 : max μ₀ (f μ) ≤ max μ₀ (⨆ μ : Set.Iic (ℶ_ (h o + 1)), f μ) :=
      max_le_max le_rfl (le_ciSup (f := fun μ : Set.Iic (ℶ_ (h o + 1)) => f μ) hb
        ⟨μ, hμ.trans (beth_mono le_self_add)⟩)
    have h2 : g (h o + 1) ≤ h (o + 1) := by
      simpa [h, deriv_add_one] using iterate_le_nfp g (deriv g o + 1) 1
    calc max μ₀ (f μ) < succ (max μ₀ (⨆ μ : Set.Iic (ℶ_ (h o + 1)), f μ)) :=
          lt_succ_of_le h1
      _ ≤ ℶ_ (g (h o + 1)) := le_beth_ord _
      _ ≤ ℶ_ (h (o + 1)) := beth_mono h2
  have hle : ∀ o < c.ord, ℶ_ (h (o + 1)) ≤ ℶ_ (h c.ord) := fun o ho =>
    beth_mono (hh.monotone (hlim.add_one_lt ho).le)
  refine ⟨ℶ_ (h c.ord), ?_, ?_, ?_, fun μ hμ => ?_, fun a => ℶ_ (h a), ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans_lt ((key 0 0 zero_le).trans_le (hle 0 hlim.bot_lt))
  · exact (isStrongLimit_beth.mpr (hh.map_isSuccLimit hlim).isSuccPrelimit).isStrongPrelimit
  · rw [cof_map_of_isNormal hN hlim, hc.cof_ord]
  · obtain ⟨o, ho, hμo⟩ := (hN.lt_iff_exists_lt hlim).1 (ord_lt_ord.2 hμ)
    exact (le_max_right _ _).trans_lt ((key o μ (ord_lt_ord.1 hμo).le).trans_le (hle o ho))
  · exact fun a b hab => beth_strictMono (hh.strictMono hab)
  · exact fun a => beth_strictMono (hh.strictMono a.2)
  · intro μ hμ
    obtain ⟨o, ho, hμo⟩ := (hN.lt_iff_exists_lt hlim).1 (ord_lt_ord.2 hμ)
    exact ⟨⟨o, ho⟩, ord_lt_ord.1 hμo⟩

/-- For every function `f` on cardinals and every cardinal `μ₀` there is a strong limit cardinal
`κ > μ₀` of cofinality `ℵ₁` such that `f μ < κ` for every `μ < κ`, together with a strictly
increasing family of cardinals below `κ`, indexed by `ω₁`, whose values are cofinal in `κ`. -/
theorem exists_isStrongPrelimit_gt_forall_lt_cof_eq_aleph_one (f : Cardinal.{u} → Cardinal.{u})
    (μ₀ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsStrongPrelimit κ ∧ κ.ord.cof = ℵ₁ ∧ (∀ μ < κ, f μ < κ) ∧
      ∃ g : Set.Iio (ω₁ : Ordinal.{u}) → Cardinal.{u}, StrictMono g ∧ (∀ a, g a < κ) ∧
        ∀ μ < κ, ∃ a, μ < g a := by
  have := exists_isStrongPrelimit_gt_forall_lt_cof_eq f μ₀ isRegular_aleph_one
  rwa [ord_aleph] at this

/-- For every function `f` on cardinals and every cardinal `μ₀` there is a strong limit cardinal
`κ > μ₀` with `ℵ₀ < cf(κ)` such that `f μ < κ` for every `μ < κ`. -/
theorem exists_isStrongPrelimit_gt_forall_lt (f : Cardinal.{u} → Cardinal.{u})
    (μ₀ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, μ₀ < κ ∧ IsStrongPrelimit κ ∧ ℵ₀ < κ.ord.cof ∧ ∀ μ < κ, f μ < κ :=
  let ⟨κ, hμκ, hsl, hcof, hf, _⟩ := exists_isStrongPrelimit_gt_forall_lt_cof_eq_aleph_one f μ₀
  ⟨κ, hμκ, hsl, hcof ▸ aleph0_lt_aleph_one, hf⟩

end Cardinal
