/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Compatible lifts of a cocycle along a sequence of complexes

Let `M₀ ⟶ M₁ ⟶ ⋯` be a sequence of monomorphisms in a preadditive category, with a cocone
`Mₛ ⟶ M'`, and `G₀ ⟶ G₁ ⟶ ⋯` a sequence of cochain complexes with a cocone `Gᵣ ⟶ I`, all with
injective terms.  A cocycle `θ : M' ⟶ I⁰` is given.  Suppose that the cocycles of `I` in degrees `0`
and `-1` on each `Mₛ` lift to some `Gᵣ` up to coboundaries, and that a cocycle of `Gᵣ` in degree `0`
which is a coboundary in `I` is a coboundary in some `Gᵣ'`.  Then `θ` lifts to a system of cocycles
`Mₛ ⟶ Gᵣ₍ₛ₎⁰` which is strictly compatible with the transition morphisms, together with a compatible
system of homotopies to `θ`.

## Main definitions

* `CochainComplex.LiftsCocycles`, `CochainComplex.DetectsCoboundaries`: the two conditions.

## Main results

* `CochainComplex.exists_compatible_lifts`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] (G : ℕ ⥤ CochainComplex C ℤ)
  {I : CochainComplex C ℤ} (c : ∀ r, G.obj r ⟶ I)

/-- Every cocycle of `I` in degree `n` on `M`, that is, every `z : M ⟶ Iⁿ` with `z ≫ d = 0`, is up
to a coboundary the image of a cocycle of `Gᵣ` for some `r` larger than any given number. -/
def LiftsCocycles (M : C) (m n p : ℤ) : Prop :=
  ∀ (r : ℕ) (z : M ⟶ I.X n), z ≫ I.d n p = 0 → ∃ (r' : ℕ) (_ : r ≤ r') (w : M ⟶ (G.obj r').X n)
    (y : M ⟶ I.X m), w ≫ (G.obj r').d n p = 0 ∧ z = w ≫ (c r').f n + y ≫ I.d m n

/-- A cocycle of `Gᵣ` in degree `n` on `M` whose image in `I` is a coboundary becomes a coboundary
in `Gᵣ'` for some `r' ≥ r`. -/
def DetectsCoboundaries (M : C) (m n p : ℤ) : Prop :=
  ∀ (r : ℕ) (w : M ⟶ (G.obj r).X n) (y : M ⟶ I.X m), w ≫ (G.obj r).d n p = 0 →
    w ≫ (c r).f n = y ≫ I.d m n → ∃ (r' : ℕ) (h : r ≤ r') (e : M ⟶ (G.obj r').X m),
      w ≫ (G.map (homOfLE h)).f n = e ≫ (G.obj r').d m n

variable {G c}

private theorem map_f_comp_f (hc : ∀ {r r' : ℕ} (h : r ≤ r'), G.map (homOfLE h) ≫ c r' = c r)
    {r r' : ℕ} (h : r ≤ r') (n : ℤ) : (G.map (homOfLE h)).f n ≫ (c r').f n = (c r).f n := by
  rw [← HomologicalComplex.comp_f, hc]

variable (G) in
private theorem map_f_comp_map_f {r r' r'' : ℕ} (h : r ≤ r') (h' : r' ≤ r'') (n : ℤ) :
    (G.map (homOfLE h)).f n ≫ (G.map (homOfLE h')).f n = (G.map (homOfLE (h.trans h'))).f n := by
  rw [← HomologicalComplex.comp_f, ← G.map_comp, homOfLE_comp]

/-- A lift of the cocycle `θ` on `N`, up to a coboundary, which extends the given lift `b` on `M`.
-/
private theorem exists_lift_comp_eq
    (hc : ∀ {r r' : ℕ} (h : r ≤ r'), G.map (homOfLE h) ≫ c r' = c r)
    [∀ r n, Injective ((G.obj r).X n)] {M N : C} (i : M ⟶ N) [Mono i]
    (h₀ : LiftsCocycles G c N (-1) 0 1) (h₂ : DetectsCoboundaries G c M (-1) 0 1)
    (θ : N ⟶ I.X 0) (hθ : θ ≫ I.d 0 1 = 0) {r : ℕ} (b : M ⟶ (G.obj r).X 0)
    (hb : b ≫ (G.obj r).d 0 1 = 0) (k : M ⟶ I.X (-1))
    (hk : b ≫ (c r).f 0 = i ≫ θ + k ≫ I.d (-1) 0) :
    ∃ (r' : ℕ) (h : r < r') (b' : N ⟶ (G.obj r').X 0) (l : N ⟶ I.X (-1)),
      b' ≫ (G.obj r').d 0 1 = 0 ∧ b' ≫ (c r').f 0 = θ + l ≫ I.d (-1) 0 ∧
        i ≫ b' = b ≫ (G.map (homOfLE h.le)).f 0 := by
  obtain ⟨r₁, hr₁, w, y, hw, hθw⟩ := h₀ (r + 1) θ hθ
  have hr : r ≤ r₁ := (Nat.le_succ r).trans hr₁
  obtain ⟨r₂, hr₂, e, he⟩ := h₂ r₁ (i ≫ w - b ≫ (G.map (homOfLE hr)).f 0) (-(i ≫ y) - k)
    (by simp [hw, reassoc_of% hb]) (by
      simp only [Preadditive.sub_comp, Category.assoc, map_f_comp_f hc, hk, Preadditive.neg_comp]
      rw [hθw]
      simp only [Preadditive.comp_add]
      abel)
  let e' := Injective.factorThru e i
  have he' : i ≫ e' = e := Injective.comp_factorThru e i
  refine ⟨r₂, (Nat.lt_of_succ_le hr₁).trans_le hr₂,
    w ≫ (G.map (homOfLE hr₂)).f 0 - e' ≫ (G.obj r₂).d (-1) 0, -y - e' ≫ (c r₂).f (-1),
    by simp [reassoc_of% hw], ?_, ?_⟩
  · rw [hθw]
    simp only [Preadditive.sub_comp, Category.assoc, map_f_comp_f hc, Preadditive.neg_comp,
      HomologicalComplex.Hom.comm]
    abel
  · simp only [Preadditive.sub_comp, Category.assoc, map_f_comp_map_f] at he
    simp only [Preadditive.comp_sub, reassoc_of% he', ← he]
    abel

/-- A lift `b` of the cocycle `θ` on `N`, with a homotopy `l`, is corrected at a later stage so that
the homotopy extends a given homotopy `k` on `M`. -/
private theorem exists_homotopy_comp_eq
    (hc : ∀ {r r' : ℕ} (h : r ≤ r'), G.map (homOfLE h) ≫ c r' = c r)
    [∀ r n, Injective ((G.obj r).X n)] [∀ n, Injective (I.X n)] {M N : C} (i : M ⟶ N) [Mono i]
    (h₁ : LiftsCocycles G c M (-2) (-1) 0) (θ : N ⟶ I.X 0) {r : ℕ} (b : N ⟶ (G.obj r).X 0)
    (hb : b ≫ (G.obj r).d 0 1 = 0) (l : N ⟶ I.X (-1)) (hl : b ≫ (c r).f 0 = θ + l ≫ I.d (-1) 0)
    (k : M ⟶ I.X (-1)) (hk : i ≫ b ≫ (c r).f 0 = i ≫ θ + k ≫ I.d (-1) 0) :
    ∃ (r' : ℕ) (h : r ≤ r') (b' : N ⟶ (G.obj r').X 0) (k' : N ⟶ I.X (-1)),
      b' ≫ (G.obj r').d 0 1 = 0 ∧ b' ≫ (c r').f 0 = θ + k' ≫ I.d (-1) 0 ∧
        i ≫ b' = i ≫ b ≫ (G.map (homOfLE h)).f 0 ∧ i ≫ k' = k := by
  obtain ⟨r₃, hr₃, z, x, hz, hzx⟩ := h₁ r (i ≫ l - k) (by
    rw [hl, Preadditive.comp_add] at hk
    rw [Preadditive.sub_comp, Category.assoc, add_left_cancel hk, sub_self])
  let z' := Injective.factorThru z i
  let x' := Injective.factorThru x i
  have hz' : i ≫ z' = z := Injective.comp_factorThru z i
  have hx' : i ≫ x' = x := Injective.comp_factorThru x i
  refine ⟨r₃, hr₃, b ≫ (G.map (homOfLE hr₃)).f 0 - z' ≫ (G.obj r₃).d (-1) 0,
    l - z' ≫ (c r₃).f (-1) - x' ≫ I.d (-2) (-1), ?_, ?_, ?_, ?_⟩
  · simp [reassoc_of% hb]
  · simp only [Preadditive.sub_comp, Category.assoc, map_f_comp_f hc, hl,
      HomologicalComplex.Hom.comm, HomologicalComplex.d_comp_d, comp_zero, sub_zero]
    abel
  · rw [Preadditive.comp_sub, reassoc_of% hz', hz, sub_zero]
  · rw [Preadditive.comp_sub, Preadditive.comp_sub, reassoc_of% hz', reassoc_of% hx', sub_sub,
      ← hzx, sub_sub_cancel]

/-- A lift `b` of `i ≫ θ` on `M` with a homotopy `k` extends, at a later stage, along the
monomorphism `i : M ⟶ N` to a lift of `θ` on `N` with a homotopy that extends `k`. -/
private theorem exists_lift_succ (hc : ∀ {r r' : ℕ} (h : r ≤ r'), G.map (homOfLE h) ≫ c r' = c r)
    [∀ r n, Injective ((G.obj r).X n)] [∀ n, Injective (I.X n)] {M N : C} (i : M ⟶ N) [Mono i]
    (h₀ : LiftsCocycles G c N (-1) 0 1) (h₁ : LiftsCocycles G c M (-2) (-1) 0)
    (h₂ : DetectsCoboundaries G c M (-1) 0 1) (θ : N ⟶ I.X 0) (hθ : θ ≫ I.d 0 1 = 0) {r : ℕ}
    (b : M ⟶ (G.obj r).X 0) (hb : b ≫ (G.obj r).d 0 1 = 0) (k : M ⟶ I.X (-1))
    (hk : b ≫ (c r).f 0 = i ≫ θ + k ≫ I.d (-1) 0) :
    ∃ (r' : ℕ) (h : r < r') (b' : N ⟶ (G.obj r').X 0) (k' : N ⟶ I.X (-1)),
      b' ≫ (G.obj r').d 0 1 = 0 ∧ b' ≫ (c r').f 0 = θ + k' ≫ I.d (-1) 0 ∧
        i ≫ b' = b ≫ (G.map (homOfLE h.le)).f 0 ∧ i ≫ k' = k := by
  obtain ⟨r₂, hr₂, b₂, l₂, hb₂, hb₂c, hib₂⟩ := exists_lift_comp_eq hc i h₀ h₂ θ hθ b hb k hk
  obtain ⟨r₃, hr₃, b₃, k₃, hb₃, hb₃c, hib₃, hik₃⟩ := exists_homotopy_comp_eq hc i h₁ θ b₂ hb₂ l₂
    hb₂c k (by rw [reassoc_of% hib₂, map_f_comp_f hc, hk])
  exact ⟨r₃, hr₂.trans_le hr₃, b₃, k₃, hb₃, hb₃c,
    by rw [hib₃, reassoc_of% hib₂, map_f_comp_map_f], hik₃⟩

/-- **Compatible lifts.**  Let `M₀ ⟶ M₁ ⟶ ⋯` be a sequence of monomorphisms with a cocone
`Mₛ ⟶ M'`, let `G₀ ⟶ G₁ ⟶ ⋯` be a sequence of complexes with a cocone `c` to `I`, all with injective
terms, and let `θ : M' ⟶ I⁰` be a cocycle.  If the cocycles of `I` in degrees `0` and `-1` on each
`Mₛ` lift to some `Gᵣ` up to coboundaries, and coboundaries in degree `0` are detected by some `Gᵣ`,
then there are `r₀ < r₁ < ⋯`, cocycles `bₛ : Mₛ ⟶ Gᵣ₍ₛ₎⁰` compatible with the transition morphisms,
and homotopies `kₛ` from `bₛ` to `θ`, compatible as well. -/
theorem exists_compatible_lifts (hc : ∀ {r r' : ℕ} (h : r ≤ r'), G.map (homOfLE h) ≫ c r' = c r)
    [∀ r n, Injective ((G.obj r).X n)] [∀ n, Injective (I.X n)] (M : ℕ ⥤ C)
    [∀ s, Mono (M.map (homOfLE (Nat.le_succ s)))] {M' : C} (h : ∀ s, M.obj s ⟶ M')
    (hM : ∀ s, M.map (homOfLE (Nat.le_succ s)) ≫ h (s + 1) = h s)
    (h₀ : ∀ s, LiftsCocycles G c (M.obj s) (-1) 0 1)
    (h₁ : ∀ s, LiftsCocycles G c (M.obj s) (-2) (-1) 0)
    (h₂ : ∀ s, DetectsCoboundaries G c (M.obj s) (-1) 0 1) (θ : M' ⟶ I.X 0)
    (hθ : θ ≫ I.d 0 1 = 0) :
    ∃ (r : ℕ → ℕ) (hr : StrictMono r) (b : ∀ s, M.obj s ⟶ (G.obj (r s)).X 0)
      (k : ∀ s, M.obj s ⟶ I.X (-1)), ∀ s, b s ≫ (G.obj (r s)).d 0 1 = 0 ∧
        b s ≫ (c (r s)).f 0 = h s ≫ θ + k s ≫ I.d (-1) 0 ∧
          M.map (homOfLE (Nat.le_succ s)) ≫ b (s + 1) =
            b s ≫ (G.map (homOfLE (hr.monotone (Nat.le_succ s)))).f 0 ∧
              M.map (homOfLE (Nat.le_succ s)) ≫ k (s + 1) = k s := by
  let T (s : ℕ) := {x : (r : ℕ) × (M.obj s ⟶ (G.obj r).X 0) × (M.obj s ⟶ I.X (-1)) //
    x.2.1 ≫ (G.obj x.1).d 0 1 = 0 ∧
      x.2.1 ≫ (c x.1).f 0 = h s ≫ θ + x.2.2 ≫ I.d (-1) 0}
  have hT₀ : Nonempty (T 0) := by
    obtain ⟨r, -, w, y, hw, hwy⟩ := h₀ 0 0 (h 0 ≫ θ) (by simp [hθ])
    exact ⟨⟨r, w, -y⟩, hw, by simp [hwy]⟩
  have hT (s : ℕ) (x : T s) : ∃ (x' : T (s + 1)) (hx : x.1.1 < x'.1.1),
      M.map (homOfLE (Nat.le_succ s)) ≫ x'.1.2.1 = x.1.2.1 ≫ (G.map (homOfLE hx.le)).f 0 ∧
        M.map (homOfLE (Nat.le_succ s)) ≫ x'.1.2.2 = x.1.2.2 := by
    obtain ⟨⟨r, b, k⟩, hb, hk⟩ := x
    obtain ⟨r', hr', b', k', h₁', h₂', h₃', h₄'⟩ := exists_lift_succ hc
      (M.map (homOfLE (Nat.le_succ s))) (h₀ (s + 1)) (h₁ s) (h₂ s) (h (s + 1) ≫ θ)
      (by simp [hθ]) b hb k (by rw [← Category.assoc, hM, hk])
    exact ⟨⟨⟨r', b', k'⟩, h₁', h₂'⟩, hr', h₃', h₄'⟩
  choose f hf₁ hf₂ hf₃ using hT
  let x (s : ℕ) : T s := Nat.rec hT₀.some f s
  exact ⟨fun s ↦ (x s).1.1, strictMono_nat_of_lt_succ fun s ↦ hf₁ s (x s), fun s ↦ (x s).1.2.1,
    fun s ↦ (x s).1.2.2, fun s ↦ ⟨(x s).2.1, (x s).2.2, hf₂ s (x s), hf₃ s (x s)⟩⟩

end CochainComplex
