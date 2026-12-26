/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Preadditive.SequenceFactors
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.Pretriangulated
public import FourierMukai.WeakApproximability.CoprodRetract
public import FourierMukai.WeakApproximability.HomVanishing
public import FourierMukai.WeakApproximability.CompactThick
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Compactly generated `t`-structures (Alonso--Jeremías--Souto)

Source: Lank--Pauwels, *Gluing weak approximability along recollements* (LP26),
§2.1.3 (`sec:prelim_t-structures_t_structures`): for a compact object `G` of a
triangulated category with small coproducts,
`Coprod({G[n] : n ≥ 0}) = ⟨G⟩^{(-∞,0]}` is an aisle.  LP26 cites Neeman 2021b,
Theorem 2.3 and Canonaco--Haesemeyer--Neeman--Stellari 2024, Theorem 2.3.3
(generalizing Alonso--Jeremías--Souto 2003, Theorem A.1).

## What is proved

* `exists_finset_sum_of_isCompactAb`: a morphism from an `Ab`-compact object
  into a small coproduct is a finite sum of morphisms through the coprojections.
* `milnor_inj`: for the Milnor (homotopy) colimit triangle
  `∐ Aₖ --(1 - σ)--> ∐ Aₖ → hocolim Aₖ`, postcomposition with `1 - σ` is
  injective on maps out of a compact object.
* `exists_aisle_triangle`: for every `E` there is a distinguished triangle
  `X → E → Y → X[1]` with `X ∈ Coprod(shiftTail G 0)` and `Hom(G[n], Y) = 0`
  for all `n ≥ 0`.  The construction is the classical one: `X` is the Milnor
  colimit of objects `Aₖ ∈ Coprod(shiftTail G 0)`, where `A₀` is the coproduct
  of all `G[n] → E` (`n ≥ 0`) and `Aₖ₊₁` kills every `G[m] → Aₖ` (`m ≥ -1`)
  that vanishes in `E`.
* `compactTStructure G hG : TStructure C` with
  `(compactTStructure G hG).le n = Coprod (shiftTail G (-n))`, in particular
  `compactTStructure_le_zero : (compactTStructure G hG).le 0 = Coprod (shiftTail G 0)`,
  and the coaisle `ge n` is `{Y | Hom(G[k], Y) = 0 for all k ≥ 1 - n}`.

## Implementation notes

`C` is pretriangulated with `HasCoproducts.{v} C` (coproducts indexed by types of the Hom universe,
the coproducts used by `Coprod`), and `G` is compact in the sense of `IsCompactAb`: `Hom(G, -)`,
with values in abelian groups, preserves small coproducts.  The octahedral axiom is not used.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Finite support for maps out of compact objects -/

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A morphism from a compact object into a small coproduct factors
through finitely many coprojections. -/
theorem exists_finset_sum_of_isCompactAb {H : C} (hH : IsCompactAb.{w} H)
    {J : Type w} (X : J → C) [HasCoproduct X] (v : H ⟶ ∐ X) :
    ∃ (S : Finset J) (y : ∀ j, H ⟶ X j), v = ∑ j ∈ S, y j ≫ Sigma.ι X j := by
  classical
  obtain ⟨z, hz⟩ := (bijective_sumMap_of_isColimit hH (c := Cofan.mk (∐ X) (Sigma.ι X))
    (coproductIsCoproduct X)).surjective v
  refine ⟨z.support, fun j ↦ z j, hz.symm.trans ?_⟩
  exact DFinsupp.sumAddHom_apply _ z

/-! ### Sequences and the Milnor colimit -/

section Milnor

variable [HasCoproducts.{v} C]

/-- The coproduct `∐ₖ Aₖ` of a sequence, indexed by `ULift ℕ`.  An abbreviation, so that Mathlib's
lemmas on coproducts apply to it. -/
abbrev seqCoprod (A : ℕ → C) : C := ∐ fun k : ULift.{v} ℕ ↦ A k.down

/-- The coprojection `Aₖ ⟶ ∐ Aₖ`.  An abbreviation, so that a morphism out of the coproduct,
determined by its composites with Mathlib's `Sigma.ι`, can be rewritten with the lemmas on
`seqι`. -/
abbrev seqι (A : ℕ → C) (k : ℕ) : A k ⟶ seqCoprod A :=
  Sigma.ι (fun k : ULift.{v} ℕ ↦ A k.down) ⟨k⟩

/-- The shift map `σ : ∐ Aₖ ⟶ ∐ Aₖ`, which is `sₖ` followed by the `k+1`st
coprojection on the `k`th summand. -/
def seqShift (A : ℕ → C) (s : ∀ k, A k ⟶ A (k + 1)) : seqCoprod A ⟶ seqCoprod A :=
  Sigma.desc fun k ↦ s k.down ≫ seqι A (k.down + 1)

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
@[reassoc (attr := simp)]
lemma ι_seqShift (A : ℕ → C) (s : ∀ k, A k ⟶ A (k + 1)) (k : ℕ) :
    seqι A k ≫ seqShift A s = s k ≫ seqι A (k + 1) := by
  simp [seqShift, seqι]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
lemma seqShift_π_zero (A : ℕ → C) (s : ∀ k, A k ⟶ A (k + 1)) :
    seqShift A s ≫ Sigma.π (fun k : ULift.{v} ℕ ↦ A k.down) ⟨0⟩ = 0 := by
  apply Sigma.hom_ext
  rintro ⟨k⟩
  rw [comp_zero, ι_seqShift_assoc, Sigma.ι_π_of_ne _ (by simp), comp_zero]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
lemma seqShift_π_succ (A : ℕ → C) (s : ∀ k, A k ⟶ A (k + 1)) (j : ℕ) :
    seqShift A s ≫ Sigma.π (fun k : ULift.{v} ℕ ↦ A k.down) ⟨j + 1⟩ =
      Sigma.π (fun k : ULift.{v} ℕ ↦ A k.down) ⟨j⟩ ≫ s j := by
  apply Sigma.hom_ext
  rintro ⟨k⟩
  rw [ι_seqShift_assoc]
  by_cases h : k = j
  · subst h
    simp
  · rw [Sigma.ι_π_of_ne _ (by simpa using h), comp_zero, ← Category.assoc,
      Sigma.ι_π_of_ne _ (by simpa using h), zero_comp]

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- **Injectivity of `1 - σ` on compact sources.**  If `H` is compact and
`v : H ⟶ ∐ Aₖ` satisfies `v ≫ (1 - σ) = 0`, then `v = 0`.  The finite support
of `v` (compactness) and the projections reduce this to the recursion
`v_0 = 0`, `v_{j+1} = v_j ≫ s_j`. -/
theorem milnor_inj (A : ℕ → C) (s : ∀ k, A k ⟶ A (k + 1)) {H : C}
    (hH : IsCompactAb.{v} H) (v : H ⟶ seqCoprod A)
    (hv : v ≫ (𝟙 _ - seqShift A s) = 0) : v = 0 := by
  have hσ : v = v ≫ seqShift A s := by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hv
    exact hv
  have hproj : ∀ j, v ≫ Sigma.π (fun k : ULift.{v} ℕ ↦ A k.down) ⟨j⟩ = 0 := by
    intro j
    induction j with
    | zero => rw [hσ, Category.assoc, seqShift_π_zero, comp_zero]
    | succ j ih => rw [hσ, Category.assoc, seqShift_π_succ, ← Category.assoc, ih,
        zero_comp]
  obtain ⟨S, y, hy⟩ := exists_finset_sum_of_isCompactAb hH
    (fun k : ULift.{v} ℕ ↦ A k.down) v
  have hcoef : ∀ j ∈ S, y j = 0 := by
    intro j hj
    have h := hproj j.down
    rw [hy, Preadditive.sum_comp] at h
    rw [Finset.sum_eq_single_of_mem j hj] at h
    · rw [Category.assoc] at h
      rwa [Sigma.ι_π_eq_id, Category.comp_id] at h
    · intro i _ hij
      rw [Category.assoc, Sigma.ι_π_of_ne _ hij, comp_zero]
  rw [hy]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [hcoef j hj, zero_comp]

end Milnor

/-! ### The killing step -/

section Kill

variable [HasCoproducts.{v} C] (G : C)

/-- The index type of the maps to be killed: `G[m] ⟶ A`, `m ≥ -1`, vanishing
after `a : A ⟶ E`.  An abbreviation, so that the coproducts indexed by this type exist in `C`. -/
abbrev KillIndex {A E : C} (a : A ⟶ E) : Type v :=
  Σ m : {m : ℤ // -1 ≤ m}, {u : G⟦(m : ℤ)⟧ ⟶ A // u ≫ a = 0}

/-- One killing step.  From `a : A ⟶ E` with `A` in the aisle, produce
`s : A ⟶ A'` and `a' : A' ⟶ E` with `s ≫ a' = a`, `A'` in the aisle, and every
`u : G[m] ⟶ A` (`m ≥ -1`) with `u ≫ a = 0` killed by `s`. -/
structure KillStep {A E : C} (a : A ⟶ E) where
  /-- The new object. -/
  obj : C
  /-- The transition map. -/
  s : A ⟶ obj
  /-- The new map to `E`. -/
  a' : obj ⟶ E
  /-- The map `a` factors through the transition map. -/
  fac : s ≫ a' = a
  /-- Every `u : G[m] ⟶ A`, `m ≥ -1`, which is zero in `E` becomes zero in the new object. -/
  kill : ∀ (m : ℤ), -1 ≤ m → ∀ u : G⟦m⟧ ⟶ A, u ≫ a = 0 → u ≫ s = 0
  /-- If `A` lies in `Coprod {G[n] : n ≥ 0}`, so does the new object. -/
  mem : Coprod.{v} (shiftTail G 0) A → Coprod.{v} (shiftTail G 0) obj

omit [HasCoproducts.{v} C] in
lemma coprod_shiftTail_shift_of_add_eq {n a n' : ℤ} (h : a + n' = n) {X : C}
    (hX : Coprod.{v} (shiftTail G (-n)) X) : Coprod.{v} (shiftTail G (-n')) (X⟦a⟧) := by
  have h' := map_shift_coprod (shiftTail G (-n)) a hX
  rw [shiftImage_shiftTail] at h'
  rwa [show -n + a = -n' by lia] at h'

/-- Every morphism `a : A ⟶ E` has a killing step. -/
theorem nonempty_killStep {A E : C} (a : A ⟶ E) : Nonempty (KillStep G a) := by
  let X : KillIndex G a → C := fun x ↦ G⟦(x.1 : ℤ)⟧
  let κ : ∐ X ⟶ A := Sigma.desc fun x ↦ x.2.1
  have hκ : κ ≫ a = 0 := by
    apply Sigma.hom_ext
    intro x
    simp [κ, x.2.2]
  obtain ⟨A', s, d, hT⟩ := distinguished_cocone_triangle κ
  obtain ⟨a', ha'⟩ := Triangle.yoneda_exact₂ _ hT a hκ
  have hK : Coprod.{v} (shiftTail G (-1)) (∐ X) :=
    Coprod.of_sigma X fun x ↦ Coprod.of_mem _ ⟨x.1.1, x.1.2, ⟨Iso.refl _⟩⟩
  refine ⟨{ obj := A', s := s, a' := a', fac := ha'.symm, kill := ?_, mem := ?_ }⟩
  · intro m hm u hu
    have hu' : u = Sigma.ι X ⟨⟨m, hm⟩, ⟨u, hu⟩⟩ ≫ κ := by simp [κ]
    rw [hu', Category.assoc]
    have := comp_distTriang_mor_zero₁₂ _ hT
    dsimp at this
    rw [this, comp_zero]
  · intro hA
    exact Coprod.of_extension _ (rot_of_distTriang _ hT) hA (by
      simpa using coprod_shiftTail_shift_of_add_eq G (n := 1) (n' := 0) (add_zero 1) hK)

/-- A chosen killing step. -/
def killStep {A E : C} (a : A ⟶ E) : KillStep G a :=
  Classical.choice (nonempty_killStep G a)

/-- The index type of the coproduct of all `G[n] ⟶ E`, `n ≥ 0`: the pairs of an integer `n ≥ 0`
and a morphism `G[n] ⟶ E`.  An abbreviation, so that the coproducts indexed by this type exist in
`C`. -/
abbrev startIndex (E : C) : Type v := Σ n : {n : ℤ // 0 ≤ n}, (G⟦(n : ℤ)⟧ ⟶ E)

/-- The sequence `(Aₖ, aₖ : Aₖ ⟶ E)`. -/
def killSeq (E : C) : ℕ → Σ A : C, (A ⟶ E)
  | 0 => ⟨∐ fun x : startIndex G E ↦ G⟦(x.1 : ℤ)⟧, Sigma.desc fun x ↦ x.2⟩
  | k + 1 => ⟨(killStep G (killSeq E k).2).obj, (killStep G (killSeq E k).2).a'⟩

end Kill

/-! ### Existence of the aisle triangle -/

section Existence

variable [HasCoproducts.{v} C] (G : C)

lemma killSeq_mem (E : C) (k : ℕ) : Coprod.{v} (shiftTail G 0) (killSeq G E k).1 := by
  induction k with
  | zero =>
    exact Coprod.of_sigma _ fun x ↦ Coprod.of_mem _ ⟨x.1.1, x.1.2, ⟨Iso.refl _⟩⟩
  | succ k ih => exact (killStep G (killSeq G E k).2).mem ih

/-- The Milnor colimit `X` of the sequence `killSeq G E`: it is the third object of a distinguished
triangle on `1 - σ`, it lies in `Coprod (shiftTail G 0)`, the maps `Aₖ ⟶ X` are compatible with the
transition maps, and there is a map `X ⟶ E` that induces the maps `aₖ : Aₖ ⟶ E`. -/
private theorem exists_milnorColimit_killSeq (E : C) :
    ∃ (X : C) (π : seqCoprod (fun k ↦ (killSeq G E k).1) ⟶ X)
      (δ : X ⟶ (seqCoprod fun k ↦ (killSeq G E k).1)⟦(1 : ℤ)⟧) (a : X ⟶ E),
      Triangle.mk (𝟙 _ - seqShift _ fun k ↦ (killStep G (killSeq G E k).2).s) π δ ∈ distTriang C ∧
      Coprod.{v} (shiftTail G 0) X ∧
      (∀ k, seqι (fun k ↦ (killSeq G E k).1) k ≫ π =
        (killStep G (killSeq G E k).2).s ≫ seqι (fun k ↦ (killSeq G E k).1) (k + 1) ≫ π) ∧
      ∀ k, (seqι (fun k ↦ (killSeq G E k).1) k ≫ π) ≫ a = (killSeq G E k).2 := by
  let A : ℕ → C := fun k ↦ (killSeq G E k).1
  let s : ∀ k, A k ⟶ A (k + 1) := fun k ↦ (killStep G (killSeq G E k).2).s
  obtain ⟨X, π, δ, hM⟩ := distinguished_cocone_triangle (𝟙 (seqCoprod A) - seqShift A s)
  let adesc : seqCoprod A ⟶ E := Sigma.desc fun k ↦ (killSeq G E k.down).2
  have hadesc : (𝟙 (seqCoprod A) - seqShift A s) ≫ adesc = 0 := by
    apply Sigma.hom_ext
    rintro ⟨k⟩
    simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      ι_seqShift_assoc, comp_zero, adesc, seqι, Sigma.ι_comp_desc]
    exact sub_eq_zero.2 (killStep G (killSeq G E k).2).fac.symm
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ hM adesc hadesc
  have hsum : Coprod.{v} (shiftTail G 0) (seqCoprod A) :=
    Coprod.of_sigma _ fun k ↦ killSeq_mem G E k.down
  refine ⟨X, π, δ, a, hM, Coprod.of_extension _ (rot_of_distTriang _ hM) hsum
    (coprod_shiftTail_shift (by lia) hsum), fun k ↦ ?_, fun k ↦ ?_⟩
  · have hπ : (𝟙 (seqCoprod A) - seqShift A s) ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hM
    have h := seqι A k ≫= hπ
    rw [comp_zero, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      ι_seqShift_assoc, sub_eq_zero] at h
    exact h
  · have h := seqι A k ≫= ha
    simpa [adesc, seqι] using h.symm

/-- For a compact `G`, every `E` receives a morphism `a : X ⟶ E` with `X ∈ Coprod (shiftTail G 0)`
such that every `G⟦n⟧ ⟶ E`, `n ≥ 0`, factors through `a`, and every `G⟦m⟧ ⟶ X`, `m ≥ -1`, with
composite zero in `E` is zero. -/
theorem exists_coprod_shiftTail_hom (hG : IsCompactAb.{v} G) (E : C) :
    ∃ (X : C) (a : X ⟶ E), Coprod.{v} (shiftTail G 0) X ∧
      (∀ n : ℤ, 0 ≤ n → ∀ x : G⟦n⟧ ⟶ E, ∃ y : G⟦n⟧ ⟶ X, x = y ≫ a) ∧
      ∀ m : ℤ, -1 ≤ m → ∀ u : G⟦m⟧ ⟶ X, u ≫ a = 0 → u = 0 := by
  obtain ⟨X, π, δ, a, hM, hX, hc, hca⟩ := exists_milnorColimit_killSeq G E
  refine ⟨X, a, hX, fun n hn x ↦ ?_, fun m hm u hu ↦ ?_⟩
  · let ι₀ : G⟦n⟧ ⟶ (killSeq G E 0).1 :=
      Sigma.ι (fun x : startIndex G E ↦ G⟦(x.1 : ℤ)⟧) ⟨⟨n, hn⟩, x⟩
    refine ⟨ι₀ ≫ seqι (fun k ↦ (killSeq G E k).1) 0 ≫ π, ?_⟩
    rw [Category.assoc, hca 0]
    exact (Sigma.ι_comp_desc (fun x : startIndex G E ↦ x.2) ⟨⟨n, hn⟩, x⟩).symm
  · have hδ : u ≫ δ = 0 :=
      comp_mor₃_eq_zero_of_forall_comp_mor₁ hM (shiftNegShift (G⟦m⟧) (1 : ℤ))
        (milnor_inj (fun k ↦ (killSeq G E k).1) _
          (isCompactAb_shift _ _ (isCompactAb_shift _ _ hG))) u
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hM u hδ
    obtain ⟨S, z, hz⟩ := exists_finset_sum_of_isCompactAb (isCompactAb_shift _ _ hG) _ y
    obtain ⟨K, g, hg⟩ := Preadditive.exists_sum_comp_eq_comp _ _ _ hc S ULift.down z
    have hu' : u = g ≫ seqι (fun k ↦ (killSeq G E k).1) K ≫ π := by
      rw [← hg, hy, hz, Triangle.mk_mor₂, Preadditive.sum_comp]
      simp only [Category.assoc]
    have hga : g ≫ (killSeq G E K).2 = 0 := by rw [← hca K, ← Category.assoc, ← hu', hu]
    rw [hu', hc K, ← Category.assoc, (killStep G (killSeq G E K).2).kill m hm g hga, zero_comp]

/-- **Alonso--Jeremías--Souto, existence of the truncation triangle.**  For a
compact `G` and any `E` there is a distinguished triangle `X → E → Y → X[1]`
with `X ∈ Coprod(shiftTail G 0)` and `Hom(G[n], Y) = 0` for every `n ≥ 0`. -/
theorem exists_aisle_triangle (hG : IsCompactAb.{v} G) (E : C) :
    ∃ (X Y : C) (_ : Coprod.{v} (shiftTail G 0) X)
      (_ : ∀ n : ℤ, 0 ≤ n → ∀ f : G⟦n⟧ ⟶ Y, f = 0)
      (f : X ⟶ E) (g : E ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨X, a, hX, hfac, hinj⟩ := exists_coprod_shiftTail_hom G hG E
  obtain ⟨Y, g, h, hT⟩ := distinguished_cocone_triangle a
  refine ⟨X, Y, hX, fun n hn y ↦ ?_, a, g, h, hT⟩
  have hyh : y ≫ h = 0 :=
    comp_mor₃_eq_zero_of_forall_comp_mor₁ hT
      ((shiftFunctorAdd' C (n - 1) 1 n (by lia)).symm.app G) (hinj (n - 1) (by lia)) y
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hT y hyh
  obtain ⟨z, hz⟩ := hfac n hn x
  rw [hx, hz, Category.assoc]
  exact (congrArg (z ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero

/-! ### The `t`-structure -/

/-- The coaisle of the `t`-structure compactly generated by `G`:
`Y ∈ ge n` iff `Hom(G[k], Y) = 0` for all `k ≥ 1 - n`. -/
def coaisle (n : ℤ) : ObjectProperty C := fun Y ↦
  ∀ k : ℤ, 1 - n ≤ k → ∀ f : G⟦k⟧ ⟶ Y, f = 0

instance (n : ℤ) : (coaisle G n).IsClosedUnderIsomorphisms where
  of_iso e h := by
    intro k hk f
    rw [← cancel_mono e.inv, zero_comp]
    exact h k hk _

omit [HasCoproducts.{v} C] in
/-- If `Hom(G⟦k⟧, Y) = 0` for all `k ≥ m`, then `Hom(X, Y) = 0` for every `X` in
`Coprod {G⟦k⟧ : k ≥ m}`. -/
lemma coprod_shiftTail_le_homZeroLeft {m : ℤ} {Y : C}
    (hY : ∀ k : ℤ, m ≤ k → homZeroLeft Y (G⟦k⟧)) :
    Coprod.{v} (shiftTail G m) ≤ homZeroLeft Y := by
  apply Coprod.le
  rintro Z ⟨k, hk, ⟨e⟩⟩
  exact (homZeroLeft Y).prop_of_iso e.symm (hY k hk)

/-- **The `t`-structure compactly generated by a compact object** (Alonso--
Jeremías--Souto; LP26 §2.1.3).  Its aisle in degree `n` is
`Coprod(shiftTail G (-n))`, i.e. generated by the `G[k]`, `k ≥ -n`. -/
def compactTStructure (G : C) (hG : IsCompactAb.{v} G) : TStructure C where
  le n := Coprod.{v} (shiftTail G (-n))
  ge n := coaisle G n
  le_shift n a n' h X hX := coprod_shiftTail_shift_of_add_eq G h hX
  ge_shift n a n' h Y hY := by
    intro k hk
    have h' : homZeroLeft Y (G⟦k⟧⟦-a⟧) :=
      (homZeroLeft Y).prop_of_iso ((shiftFunctorAdd' C k (-a) (k - a) (by lia)).app G)
        (hY (k - a) (by lia))
    have h := (homZeroLeft_shift_iff _ _ _).1 h'
    rw [neg_neg] at h
    exact h
  zero' X Y f hX hY :=
    coprod_shiftTail_le_homZeroLeft G (fun k hk ↦ hY k (by lia)) X hX f
  le_zero_le := by
    apply Coprod.monotone
    rintro X ⟨k, hk, e⟩
    exact ⟨k, by lia, e⟩
  ge_one_le := fun Y hY k hk f ↦ hY k (by lia) f
  exists_triangle_zero_one E := by
    obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := exists_aisle_triangle G hG E
    exact ⟨X, Y, by simpa using hX, fun k hk ↦ hY k (by lia), f, g, h, hT⟩

@[simp]
lemma compactTStructure_le (hG : IsCompactAb.{v} G) (n : ℤ) :
    (compactTStructure G hG).le n = Coprod.{v} (shiftTail G (-n)) := rfl

@[simp]
lemma compactTStructure_ge (hG : IsCompactAb.{v} G) (n : ℤ) :
    (compactTStructure G hG).ge n = coaisle G n := rfl

/-- The degree-zero aisle is exactly `Coprod(shiftTail G 0)`, the form used in
Setup 4.4 of [LP26] (`GluingSetup`). -/
theorem compactTStructure_le_zero (hG : IsCompactAb.{v} G) :
    (compactTStructure G hG).le 0 = Coprod.{v} (shiftTail G 0) := by
  simp

omit [HasCoproducts.{v} C] in
/-- The coaisle of any `t`-structure compactly generated by `G` is described
by vanishing of maps from the shifts of `G`. -/
theorem ge_one_iff_of_compactlyGenerated (t : TStructure C)
    (ht : t.le 0 = Coprod.{v} (shiftTail G 0)) (Y : C) :
    t.ge 1 Y ↔ ∀ n : ℤ, 0 ≤ n → ∀ f : G⟦n⟧ ⟶ Y, f = 0 := by
  constructor
  · intro hY n hn f
    have hGn : t.le 0 (G⟦n⟧) := by
      rw [ht]; exact Coprod.of_mem _ ⟨n, hn, ⟨Iso.refl _⟩⟩
    exact t.zero' f hGn hY
  · intro hY
    rw [TStructure.ge_iff_isGE, t.isGE_iff_orthogonal 0 1 (by lia)]
    intro X g hX'
    have hX : t.le 0 X := t.le_of_isLE X 0
    rw [ht] at hX
    exact coprod_shiftTail_le_homZeroLeft G hY X hX g

end Existence

end

end FourierMukai.WeakApproximability
