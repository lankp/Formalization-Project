/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Order/GradeHeight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.KrullDimension

/-!
# Height and coheight in a graded partial order

Let `δ : α → ℤ` be strictly monotone on a partial order `α`, with `δ b = δ a + 1` whenever `b`
covers `a`. For a sober space with the order of specialization, `δ` is a dimension function.

## Main results

* `Order.exists_ltSeries_of_grade`, `Order.length_le_of_grade`: the lengths of the chains between
  two comparable points.
* `Order.height_eq_of_grade`: the height of `x` is `δ x`, if the minimal points have grade `0`.
* `Order.height_add_coheight_eq_iff_of_grade`: when the height and the coheight of `x` add up to
  `m`.
-/

@[expose] public section

namespace Order

variable {α : Type*} [PartialOrder α] {δ : α → ℤ}

/-- The length of a chain is at most the difference of the grades of its ends. -/
theorem length_le_of_grade (hδ : StrictMono δ) (p : LTSeries α) :
    (p.length : ℤ) ≤ δ p.last - δ p.head := by
  induction p using RelSeries.inductionOn' with
  | singleton a => simp
  | snoc p a h ih =>
    rw [RelSeries.last_snoc, RelSeries.head_snoc, RelSeries.snoc_length]
    have := hδ h
    push_cast
    lia

/-- Between two comparable points there is a chain whose length is the difference of their grades.
-/
theorem exists_ltSeries_of_grade (hδ : StrictMono δ) (hcov : ∀ a b : α, a ⋖ b → δ b = δ a + 1)
    {x y : α} (hxy : x ≤ y) :
    ∃ p : LTSeries α, p.head = x ∧ p.last = y ∧ (p.length : ℤ) = δ y - δ x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = δ y - δ x := ⟨(δ y - δ x).toNat,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hδ.monotone hxy))⟩
  induction n generalizing y with
  | zero =>
    have hxy' : x = y := by
      by_contra hne
      have := hδ (lt_of_le_of_ne hxy hne)
      lia
    subst hxy'
    exact ⟨RelSeries.singleton _ x, rfl, rfl, by simp⟩
  | succ n ih =>
    have hlt : x < y := lt_of_le_of_ne hxy (by rintro rfl; lia)
    -- a point of largest grade in `[x, y)`
    obtain ⟨m, ⟨z, ⟨hxz, hzy⟩, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun m ↦ ∃ z, (x ≤ z ∧ z < y) ∧ δ z = m)
      ⟨δ y, fun m ⟨z, ⟨_, hzy⟩, hm⟩ ↦ hm ▸ (hδ hzy).le⟩ ⟨δ x, x, ⟨le_rfl, hlt⟩, rfl⟩
    have hcz : z ⋖ y := by
      refine ⟨hzy, fun w hzw hwy ↦ ?_⟩
      have := hmax (δ w) ⟨w, ⟨hxz.trans hzw.le, hwy⟩, rfl⟩
      exact absurd (hδ hzw) (not_lt.mpr this)
    have hdz := hcov z y hcz
    obtain ⟨p, hph, hpl, hpn⟩ := ih hxz (by lia)
    refine ⟨p.snoc y (hpl ▸ hzy), by simp [hph], by simp, ?_⟩
    rw [RelSeries.snoc_length]
    push_cast
    lia

/-- Let every point lie above a minimal one, and let the minimal points have grade `0`. Then the
height of a point is its grade. -/
theorem height_eq_of_grade (hδ : StrictMono δ) (hcov : ∀ a b : α, a ⋖ b → δ b = δ a + 1)
    (hmin : ∀ a : α, IsMin a → δ a = 0) (hbelow : ∀ a : α, ∃ c ≤ a, IsMin c) (x : α) :
    0 ≤ δ x ∧ height x = ((δ x).toNat : ℕ∞) := by
  obtain ⟨c, hcx, hc⟩ := hbelow x
  have h0 : 0 ≤ δ x := hmin c hc ▸ hδ.monotone hcx
  refine ⟨h0, le_antisymm (height_le fun p hp ↦ ?_) ?_⟩
  · obtain ⟨c', hc'p, hc'⟩ := hbelow p.head
    have h1 := length_le_of_grade hδ p
    have h2 : 0 ≤ δ p.head := hmin c' hc' ▸ hδ.monotone hc'p
    rw [hp] at h1
    exact_mod_cast (show p.length ≤ (δ x).toNat by lia)
  · obtain ⟨p, hph, hpl, hpn⟩ := exists_ltSeries_of_grade hδ hcov hcx
    rw [hmin c hc, sub_zero] at hpn
    have := length_le_height (p := p) hpl.le
    exact (by exact_mod_cast (show (δ x).toNat = p.length by lia) :
      ((δ x).toNat : ℕ∞) = p.length) ▸ this

/-- A chain that starts at `x` has length at most `δ η - δ x` for some maximal `η ≥ x`. -/
private theorem exists_isMax_length_le_of_grade (hδ : StrictMono δ)
    (habove : ∀ a : α, ∃ η, a ≤ η ∧ IsMax η) {x : α} (p : LTSeries α) (hp : p.head = x) :
    ∃ η, x ≤ η ∧ IsMax η ∧ p.length ≤ (δ η - δ x).toNat := by
  obtain ⟨η, hη, hηmax⟩ := habove p.last
  have h1 := length_le_of_grade hδ p
  have h2 := hδ.monotone hη
  rw [hp] at h1
  exact ⟨η, hp ▸ p.head_le_last.trans hη, hηmax, by lia⟩

/-- The coheight of `x` is at least `δ η - δ x` for every `η ≥ x`. -/
theorem le_coheight_of_grade (hδ : StrictMono δ) (hcov : ∀ a b : α, a ⋖ b → δ b = δ a + 1)
    {x η : α} (hxη : x ≤ η) : (((δ η - δ x).toNat : ℕ) : ℕ∞) ≤ coheight x := by
  obtain ⟨p, hph, hpl, hpn⟩ := exists_ltSeries_of_grade hδ hcov hxη
  have h : (δ η - δ x).toNat = p.length := by lia
  exact h ▸ length_le_coheight hph.ge

/-- Let every point lie below a maximal one. If the maximal points above `x` have grade at most
`m`, then the coheight of `x` is at most `m - δ x`. -/
theorem coheight_le_of_grade (hδ : StrictMono δ) (habove : ∀ a : α, ∃ η, a ≤ η ∧ IsMax η)
    {x : α} {m : ℤ} (hm : ∀ η, x ≤ η → IsMax η → δ η ≤ m) :
    coheight x ≤ (((m - δ x).toNat : ℕ) : ℕ∞) := by
  refine coheight_le fun p hp ↦ ?_
  obtain ⟨η, hxη, hη, h⟩ := exists_isMax_length_le_of_grade hδ habove p hp
  have := hm η hxη hη
  exact_mod_cast h.trans (by lia : (δ η - δ x).toNat ≤ (m - δ x).toNat)

/-- Let every point lie above a minimal one and below a maximal one, let the minimal points have
grade `0`, and let the maximal points above `x` have grade at most `m`. The height and the
coheight of `x` add up to `m` if and only if some maximal point above `x` has grade `m`. -/
theorem height_add_coheight_eq_iff_of_grade (hδ : StrictMono δ)
    (hcov : ∀ a b : α, a ⋖ b → δ b = δ a + 1) (hmin : ∀ a : α, IsMin a → δ a = 0)
    (hbelow : ∀ a : α, ∃ c ≤ a, IsMin c) (habove : ∀ a : α, ∃ η, a ≤ η ∧ IsMax η) (x : α)
    (m : ℕ) (hm : ∀ η, x ≤ η → IsMax η → δ η ≤ m) :
    height x + coheight x = (m : ℕ∞) ↔ ∃ η, x ≤ η ∧ IsMax η ∧ δ η = m := by
  obtain ⟨h0, hh⟩ := height_eq_of_grade hδ hcov hmin hbelow x
  have hup := coheight_le_of_grade hδ habove hm
  obtain ⟨c, hc⟩ : ∃ c : ℕ, coheight x = c :=
    ⟨(coheight x).toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) hup)).symm⟩
  rw [hc] at hup
  rw [hh, hc]
  have hup' : c ≤ ((m : ℤ) - δ x).toNat := by exact_mod_cast hup
  rw [← ENat.natCast_add, Nat.cast_inj]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨η, hxη, hη⟩ := habove x
    have h1 := hm η hxη hη
    have h2 := hne η hxη hη
    have h3 := hδ.monotone hxη
    have hup'' : c ≤ ((m - 1 : ℤ) - δ x).toNat := by
      have := coheight_le_of_grade (m := (m : ℤ) - 1) hδ habove
        (fun η' hxη' hη' ↦ by have := hm η' hxη' hη'; have := hne η' hxη' hη'; lia)
      rw [hc] at this
      exact_mod_cast this
    lia
  · rintro ⟨η, hxη, hη, hδη⟩
    have := le_coheight_of_grade hδ hcov hxη
    rw [hc] at this
    have h' : (δ η - δ x).toNat ≤ c := by exact_mod_cast this
    have h3 := hδ.monotone hxη
    lia

end Order
