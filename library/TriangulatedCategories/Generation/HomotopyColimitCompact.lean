/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections

/-!
# Morphisms from an approximable object to a homotopy colimit

Let `K` be the homotopy colimit of a sequence `F₀ ⟶ F₁ ⟶ ⋯` in a triangulated category.  For a
compact object `A` one has `Hom(A, K) = colim Hom(A, Fₙ)` ([Stacks, Tag 094A]).  If the category has
a `t`-structure for which `K` and the `Fₙ` are uniformly bounded below, the same holds for every
object `A` which receives, for each `m`, a morphism from a compact object with cone in degrees
`≤ m`.

## Main results

In the namespace `CategoryTheory.Pretriangulated.IsHomotopyColimitWithCoprojections`:

* `exists_comp_eq`, `exists_comp_map_eq_zero`: the statement for a compact object.
* `exists_comp_eq_of_isGE`, `exists_comp_map_eq_zero_of_isGE`: the statement for an approximable
  object.

## References

* [Stacks Project, Tag 094A](https://stacks.math.columbia.edu/tag/094A)
-/

public section

open CategoryTheory.Limits

universe w

namespace CategoryTheory.Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]

omit [HasCoproducts.{w} D] in
/-- If the cone of `f : P ⟶ A` is in degrees `≤ a - 2`, a morphism from `A` to an object in degrees
`≥ a` is determined by its composition with `f`, and every morphism from `P` to such an object
extends to `A`. -/
theorem bijective_comp_of_isLE_of_isGE (t : Triangulated.TStructure D) {P A C X : D} {f : P ⟶ A}
    {g : A ⟶ C} {k : C ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang D) (a : ℤ)
    [t.IsLE C (a - 2)] [t.IsGE X a] : Function.Bijective fun u : A ⟶ X ↦ f ≫ u := by
  constructor
  · refine (injective_iff_map_eq_zero (Preadditive.leftComp X f)).2 fun u hu ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v : C ⟶ X, u = g ≫ v := Triangle.yoneda_exact₂ _ hT u hu
    rw [hv, t.zero v (a - 2) a, comp_zero]
  · intro x
    have : t.IsLE (C⟦(-1 : ℤ)⟧) (a - 1) := t.isLE_shift C (a - 2) (-1) (a - 1)
    have h₀ (y : C⟦(-1 : ℤ)⟧ ⟶ X) : y = 0 := t.zero y (a - 1) a
    obtain ⟨x', hx'⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) x (h₀ _)
    exact ⟨x', hx'.symm⟩

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- A morphism from a compact object to a direct sum indexed by `ℕ` has only finitely many nonzero
components. -/
theorem exists_forall_comp_desc_eq_zero (A : D) [IsCompactObject.{w} A] (G : ℕ → D) [HasCoproduct G]
    (y : A ⟶ ∐ G) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → y ≫ Sigma.desc (Pi.single N (𝟙 (G N)) : ∀ n, G n ⟶ G N) = 0 := by
  classical
  let E (n : ULift.{w} ℕ) : D := G n.down
  let κ : ∐ G ⟶ ∐ E := Sigma.desc fun n ↦ Sigma.ι E ⟨n⟩
  let π (N : ℕ) : ∐ E ⟶ G N := Sigma.desc fun n ↦ (Pi.single N (𝟙 (G N)) : ∀ n, G n ⟶ G N) n.down
  have hκ (N : ℕ) : κ ≫ π N = Sigma.desc (Pi.single N (𝟙 (G N)) : ∀ n, G n ⟶ G N) :=
    Sigma.hom_ext _ _ fun n ↦ by simp [κ, π]
  suffices ∀ z : A ⟶ ∐ E, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → z ≫ π N = 0 by
    obtain ⟨N₀, h⟩ := this (y ≫ κ)
    exact ⟨N₀, fun N hN ↦ by rw [← hκ, ← Category.assoc, h N hN]⟩
  intro z
  obtain ⟨x, rfl⟩ := (IsCompactObject.bijective_toAddMonoid_rightComp_sigmaι (K := A) E).2 z
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun N _ ↦ by simp⟩
  | of k g =>
    refine ⟨k.down + 1, fun N hN ↦ ?_⟩
    have : k.down ≠ N := by lia
    rw [DirectSum.toAddMonoid_of]
    change (g ≫ Sigma.ι E k) ≫ π N = 0
    rw [Category.assoc, Sigma.ι_comp_desc, Pi.single_eq_of_ne this, comp_zero]
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    exact ⟨max N₁ N₂, fun N hN ↦ by
      rw [map_add, Preadditive.add_comp, h₁ N (by lia), h₂ N (by lia), add_zero]⟩

namespace IsHomotopyColimitWithCoprojections

variable {F : ℕ ⥤ D} [HasCoproduct F.obj] {K : D} {i : ∀ n, F.obj n ⟶ K}
  {c : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧}

omit [HasCoproducts.{w} D] in
/-- **A morphism from a compact object to a homotopy colimit factors through the sequence.** -/
theorem exists_comp_eq (h : IsHomotopyColimitWithCoprojections F K i c) (A : D)
    [IsCompactObject.{w} A] (z : A ⟶ K) : ∃ (n : ℕ) (x : A ⟶ F.obj n), x ≫ i n = z := by
  have hc := coproductIsCoproduct F.obj
  have : IsCompactObject.{w} (A⟦(-1 : ℤ)⟧) := isCompactObject_shift inferInstance (-1)
  have hz : z ≫ c = 0 := eq_zero_of_comp_shift_map_eq_zero
    (fun g hg ↦ eq_zero_of_comp_eq_zero_of_isColimitCofan F.obj _ (Sigma.ι F.obj) hc
      (fun n ↦ Sigma.ι_comp_desc _ _) _ g hg) _
    (by
      have : c ≫ (Sigma.desc fun n ↦ Sigma.ι F.obj n -
          F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1))⟦(1 : ℤ)⟧' = 0 :=
        comp_distTriang_mor_zero₃₁ _ h.mem_distTriang
      rw [Category.assoc, this, comp_zero])
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ h.mem_distTriang z hz
  obtain ⟨n, x, hx⟩ := exists_factor_comp_of_isColimitCofan F.obj
    (fun n ↦ F.map (homOfLE (Nat.le_succ n))) (Sigma.ι F.obj) hc (Sigma.desc i)
    (fun n ↦ by simp [h.map_comp_ι]) A y
  exact ⟨n, x, by rw [hy]; simpa using hx.symm⟩

/-- **A morphism from a compact object to a term of the sequence which vanishes in the homotopy
colimit vanishes in a later term.** -/
theorem exists_comp_map_eq_zero (h : IsHomotopyColimitWithCoprojections F K i c) (A : D)
    [IsCompactObject.{w} A] {n : ℕ} (x : A ⟶ F.obj n) (hx : x ≫ i n = 0) :
    ∃ (m : ℕ) (hm : n ≤ m), x ≫ F.map (homOfLE hm) = 0 := by
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ h.mem_distTriang (x ≫ Sigma.ι F.obj n) (by simpa)
  obtain ⟨N₀, hN₀⟩ := exists_forall_comp_desc_eq_zero.{w} A F.obj y
  let N := max n N₀
  let τ : ∐ F.obj ⟶ F.obj N := Sigma.desc fun k ↦ if hk : k ≤ N then F.map (homOfLE hk) else 0
  have hτ (k : ℕ) (hk : k ≤ N) : Sigma.ι F.obj k ≫ τ = F.map (homOfLE hk) := by
    rw [Sigma.ι_comp_desc, dite_eq_left hk]
  have hτ' (k : ℕ) (hk : N < k) : Sigma.ι F.obj k ≫ τ = 0 := by
    rw [Sigma.ι_comp_desc, dite_eq_right hk.not_ge]
  refine ⟨N, le_max_left _ _, ?_⟩
  have : (x ≫ Sigma.ι F.obj n) ≫ τ = 0 := by
    rw [hy, Category.assoc, ← hN₀ N (le_max_right _ _)]
    refine congrArg (y ≫ ·) (Sigma.hom_ext _ _ fun k ↦ ?_)
    change Sigma.ι F.obj k ≫ (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) ≫ τ = _
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Preadditive.sub_comp, Category.assoc]
    rcases lt_trichotomy k N with hk | rfl | hk
    · rw [hτ k hk.le, hτ (k + 1) hk, ← F.map_comp, homOfLE_comp, sub_self,
        Pi.single_eq_of_ne hk.ne]
    · rw [hτ N le_rfl, hτ' (N + 1) (by lia), comp_zero, sub_zero, Pi.single_eq_same]
      exact F.map_id N
    · rw [hτ' k hk, hτ' (k + 1) (by lia), comp_zero, sub_zero, Pi.single_eq_of_ne hk.ne']
  rwa [Category.assoc, hτ] at this

variable (t : Triangulated.TStructure D)

omit [HasCoproducts.{w} D] in
/-- **A morphism from an approximable object to a homotopy colimit factors through the sequence** if
the sequence and its homotopy colimit are bounded below: `A` receives a morphism from a compact
object with cone in degrees `≤ a - 2`, where `a` is the lower bound. -/
theorem exists_comp_eq_of_isGE (h : IsHomotopyColimitWithCoprojections F K i c) {a : ℤ}
    [t.IsGE K a] [∀ n, t.IsGE (F.obj n) a] {P A C : D} [IsCompactObject.{w} P] {f : P ⟶ A}
    {g : A ⟶ C} {k : C ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang D) [t.IsLE C (a - 2)]
    (z : A ⟶ K) : ∃ (n : ℕ) (x : A ⟶ F.obj n), x ≫ i n = z := by
  obtain ⟨n, x, hx⟩ := h.exists_comp_eq P (f ≫ z)
  obtain ⟨x', rfl⟩ := (bijective_comp_of_isLE_of_isGE t hT a).2 x
  exact ⟨n, x', (bijective_comp_of_isLE_of_isGE t hT a).1 ((Category.assoc _ _ _).symm.trans hx)⟩

/-- **A morphism from an approximable object to a term of the sequence which vanishes in the
homotopy colimit vanishes in a later term**, under the hypotheses of `exists_comp_eq_of_isGE`. -/
theorem exists_comp_map_eq_zero_of_isGE (h : IsHomotopyColimitWithCoprojections F K i c) {a : ℤ}
    [∀ n, t.IsGE (F.obj n) a] {P A C : D} [IsCompactObject.{w} P] {f : P ⟶ A} {g : A ⟶ C}
    {k : C ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang D) [t.IsLE C (a - 2)] {n : ℕ}
    (x : A ⟶ F.obj n) (hx : x ≫ i n = 0) : ∃ (m : ℕ) (hm : n ≤ m), x ≫ F.map (homOfLE hm) = 0 := by
  obtain ⟨m, hm, h'⟩ := h.exists_comp_map_eq_zero P (f ≫ x) (by rw [Category.assoc, hx, comp_zero])
  exact ⟨m, hm, (bijective_comp_of_isLE_of_isGE t hT a).1
    ((Category.assoc _ _ _).symm.trans (h'.trans comp_zero.symm))⟩

end IsHomotopyColimitWithCoprojections

section FullyFaithful

omit [HasCoproducts.{w} D] in
/-- The homotopy colimit of a sequence is unique up to an isomorphism compatible with the
coprojections. -/
theorem IsHomotopyColimitWith.exists_iso {F : ℕ ⥤ D} [HasCoproduct F.obj] {K K' : D}
    {i : ∀ n, F.obj n ⟶ K} {i' : ∀ n, F.obj n ⟶ K'} (h : IsHomotopyColimitWith F K i)
    (h' : IsHomotopyColimitWith F K' i') : ∃ φ : K ≅ K', ∀ n, i n ≫ φ.hom = i' n := by
  have key {L : D} {j : ∀ n, F.obj n ⟶ L} (hL : IsHomotopyColimitWith F L j) :
      ∃ c, IsHomotopyColimitWithCoprojections F L j c := by
    obtain ⟨p, q, hT, hp⟩ := hL
    obtain rfl : p = Sigma.desc j := Sigma.hom_ext _ _ fun n ↦ by rw [hp, Sigma.ι_comp_desc]
    exact ⟨q, isHomotopyColimitWithCoprojections_of_distTriang j q hT⟩
  obtain ⟨c, hc⟩ := key h
  obtain ⟨c', hc'⟩ := key h'
  obtain ⟨φ, hφ, -⟩ := exists_iso_of_isHomotopyColimitWithCoprojections hc hc'
  exact ⟨φ, hφ⟩

variable {D' : Type*} [Category* D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] (G : D ⥤ D') [G.CommShift ℤ]
  [G.IsTriangulated] [G.Full] [G.Faithful] {F : ℕ ⥤ D} [HasCoproduct F.obj]
  [HasCoproduct (F ⋙ G).obj] [PreservesColimit (Discrete.functor F.obj) G] {L : D'}
  {j : ∀ n, G.obj (F.obj n) ⟶ L} (t : Triangulated.TStructure D)

/-- **Morphisms from an approximable object of a subcategory to a homotopy colimit.**  Let
`G : D ⥤ D'` be a fully faithful triangulated functor preserving countable direct sums, and `L` the
homotopy colimit in `D'` of the image of a sequence `F` in `D`.  If `F` and the objects of `D` with
image `L` are in degrees `≥ a` for a `t`-structure on `D`, and `A` receives a morphism from a
compact object of `D` with cone in degrees `≤ a - 2`, then `Hom(G A, L) = colim Hom(G A, G Fₙ)`. -/
theorem IsHomotopyColimitWith.exists_comp_eq_and_exists_comp_map_eq_zero
    (h : IsHomotopyColimitWith (F ⋙ G) L j) {a : ℤ} (hF : ∀ n, t.IsGE (F.obj n) a)
    (hL : ∀ K, Nonempty (L ≅ G.obj K) → t.IsGE K a) {P A C : D} [IsCompactObject.{w} P] {f : P ⟶ A}
    {g : A ⟶ C} {k : C ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang D) [t.IsLE C (a - 2)]
    (r : ℕ) :
    (∀ z : G.obj A ⟶ L, ∃ (r' : ℕ) (_ : r ≤ r') (w : G.obj A ⟶ G.obj (F.obj r')), w ≫ j r' = z) ∧
      ∀ w : G.obj A ⟶ G.obj (F.obj r), w ≫ j r = 0 →
        ∃ (r' : ℕ) (h : r ≤ r'), w ≫ G.map (F.map (homOfLE h)) = 0 := by
  obtain ⟨K₀, i₀, c₀, h₀⟩ := exists_isHomotopyColimitWithCoprojections F
  have h₁ : IsHomotopyColimitWith (F ⋙ G) (G.obj K₀) fun n ↦ G.map (i₀ n) :=
    IsHomotopyColimitWith.map (c := i₀) ⟨_, c₀, h₀.mem_distTriang, fun _ ↦ Sigma.ι_comp_desc _ _⟩ G
  obtain ⟨φ, hφ⟩ := h.exists_iso h₁
  have := hL K₀ ⟨φ⟩
  have hi {n m : ℕ} (hnm : n ≤ m) : F.map (homOfLE hnm) ≫ i₀ m = i₀ n := by
    induction m, hnm using Nat.le_induction with
    | base => exact (congrArg (· ≫ i₀ n) (F.map_id n)).trans (Category.id_comp _)
    | succ m hnm ih =>
      rw [← homOfLE_comp hnm (Nat.le_succ m), F.map_comp, Category.assoc, h₀.map_comp_ι, ih]
  refine ⟨fun z ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨m, x, hx⟩ := h₀.exists_comp_eq_of_isGE t (a := a) hT (G.preimage (z ≫ φ.hom))
    refine ⟨max r m, le_max_left _ _, G.map (x ≫ F.map (homOfLE (le_max_right r m))), ?_⟩
    rw [← cancel_mono φ.hom, Category.assoc, hφ, ← G.map_comp, Category.assoc, hi, hx,
      G.map_preimage]
  · obtain ⟨m, hm, hx⟩ := h₀.exists_comp_map_eq_zero_of_isGE t (a := a) hT (G.preimage w)
      (G.map_injective (by
        rw [G.map_comp, G.map_preimage, G.map_zero, ← hφ, reassoc_of% hw, zero_comp]))
    exact ⟨m, hm, by simpa using congrArg G.map hx⟩

end FullyFaithful

end CategoryTheory.Pretriangulated
