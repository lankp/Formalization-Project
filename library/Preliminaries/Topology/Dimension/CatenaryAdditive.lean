/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/CatenaryAdditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Catenary
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Catenary spaces and additivity of codimension

For irreducible closed subsets `Y ⊆ Y'` of a topological space `X`, the codimension of `Y` in
`Y'` is the supremum of the lengths of chains `Y = Y₀ ⊊ Y₁ ⊊ ⋯ ⊊ Y_e = Y'` of irreducible closed
subsets, and `X` is catenary when every such codimension is finite and computed by every maximal
chain. This file proves that `X` is catenary exactly when all these codimensions are finite and
codimension is additive along triples `Y ⊆ Y' ⊆ Y''`.

The notions themselves — `IrreducibleClosedsCodim.topCodim`,
`IrreducibleClosedsCodim.IsMaximalChain` and `IrreducibleClosedsCodim.IsCatenarySpace` — live in
`Preliminaries.Topology.Dimension.Catenary`, the definition tag they formalize.

## Main results

* `exists_maximalChain_length_eq_topCodim`: a finite codimension is realized by a maximal chain.
-/

@[expose] public section

open TopologicalSpace

open IrreducibleClosedsCodim

/-! ### Chains realizing the codimension -/

/-- If `Y ≤ Y'`, there exists a chain from `Y` to `Y'`. -/
lemma exists_chain_of_le {X : Type*} [TopologicalSpace X]
    (Y Y' : IrreducibleCloseds X) (hYY' : Y ≤ Y') :
    ∃ p : LTSeries (IrreducibleCloseds X), p.head = Y ∧ p.last = Y' := by
  rcases eq_or_lt_of_le hYY' with h | h
  · refine ⟨RelSeries.singleton _ Y, ?_, ?_⟩
    · exact RelSeries.head_singleton _
    · rw [RelSeries.last_singleton]; exact h
  · refine ⟨(RelSeries.singleton _ Y).snoc Y' (by simpa using h), ?_, ?_⟩
    · simp
    · simp

/-- A supremum in `ℕ∞` over a nonempty index type is attained whenever it is not `⊤`. -/
lemma ENat.iSup_attained_of_ne_top {α : Type*} [Nonempty α] (f : α → ℕ∞)
    (h : ⨆ a, f a ≠ ⊤) : ∃ a, f a = ⨆ a, f a := by
  by_contra h_attain
  push Not at h_attain
  set s := ⨆ a, f a with hs_def
  have h_le : ∀ a, f a ≤ s := fun a => le_iSup f a
  have h_lt : ∀ a, f a < s := fun a => lt_of_le_of_ne (h_le a) (h_attain a)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s = (n : ℕ∞) :=
    ⟨_, ((ENat.ne_top_iff_exists).mp h).choose_spec.symm⟩
  have h_succ : ∀ a, f a + 1 ≤ (n : ℕ∞) := fun a =>
    Order.add_one_le_of_lt (hn ▸ h_lt a)
  have h_sup_le : ⨆ a, (f a + 1) ≤ (n : ℕ∞) := iSup_le h_succ
  have h_sup_eq : ⨆ a, (f a + 1) = s + 1 := by
    rw [← ENat.iSup_add]
  rw [h_sup_eq, hn] at h_sup_le
  exact absurd h_sup_le (by exact_mod_cast (Nat.lt_succ_self n).not_ge)

/-- If `topCodim Y Y' ≠ ⊤` and `Y ≤ Y'`, the supremum defining `topCodim` is
attained. -/
lemma exists_chain_length_eq_topCodim {X : Type*} [TopologicalSpace X]
    (Y Y' : IrreducibleCloseds X) (hYY' : Y ≤ Y')
    (h : topCodim Y Y' ≠ ⊤) :
    ∃ p : LTSeries (IrreducibleCloseds X), p.head = Y ∧ p.last = Y' ∧
      (p.length : ℕ∞) = topCodim Y Y' := by
  obtain ⟨p₀, hh₀, hl₀⟩ := exists_chain_of_le Y Y' hYY'
  have : Nonempty
      { p : LTSeries (IrreducibleCloseds X) // p.head = Y ∧ p.last = Y' } :=
    ⟨⟨p₀, hh₀, hl₀⟩⟩
  obtain ⟨⟨q, hqh, hql⟩, hq⟩ :=
    ENat.iSup_attained_of_ne_top
      (fun p : { p : LTSeries (IrreducibleCloseds X) // p.head = Y ∧ p.last = Y' } =>
        (p.1.length : ℕ∞)) h
  exact ⟨q, hqh, hql, hq⟩

/-- Given a chain from `Y` to `Y'` and an intermediate element strictly between
two consecutive entries, we can insert it to produce a strictly longer chain
with the same endpoints. -/
lemma exists_longer_chain_of_btw {X : Type*} [TopologicalSpace X]
    (Y Y' : IrreducibleCloseds X) (p : LTSeries (IrreducibleCloseds X))
    (hp1 : p.head = Y) (hp2 : p.last = Y')
    (i : Fin p.length) (Z : IrreducibleCloseds X)
    (hZ1 : p i.castSucc < Z) (hZ2 : Z < p i.succ) :
    ∃ q : LTSeries (IrreducibleCloseds X),
      q.head = Y ∧ q.last = Y' ∧ q.length = p.length + 1 := by
  refine ⟨p.insertNth i Z hZ1 hZ2, ?_, ?_, ?_⟩
  · show (p.insertNth i Z hZ1 hZ2).head = Y
    rw [show (p.insertNth i Z hZ1 hZ2).head = p.head from rfl, hp1]
  · rw [LTSeries.last_insertNth p i Z hZ1 hZ2, hp2]
  · rfl

/-- A chain of length equal to `topCodim Y Y'` (when finite) is a maximal
chain. -/
lemma isMaximalChain_of_length_eq_topCodim {X : Type*} [TopologicalSpace X]
    (Y Y' : IrreducibleCloseds X) (p : LTSeries (IrreducibleCloseds X))
    (hp1 : p.head = Y) (hp2 : p.last = Y')
    (hlen : (p.length : ℕ∞) = topCodim Y Y') :
    IsMaximalChain p Y Y' := by
  refine ⟨hp1, hp2, ?_⟩
  intro i
  by_contra hncov
  have hlt : p i.castSucc < p i.succ := p.step i
  have hbtw : ∃ Z, p i.castSucc < Z ∧ Z < p i.succ := by
    unfold CovBy at hncov
    push Not at hncov
    exact hncov hlt
  obtain ⟨Z, hZ1, hZ2⟩ := hbtw
  obtain ⟨q, hq1, hq2, hqlen⟩ :=
    exists_longer_chain_of_btw Y Y' p hp1 hp2 i Z hZ1 hZ2
  have hbound : (q.length : ℕ∞) ≤ topCodim Y Y' :=
    length_le_topCodim Y Y' q hq1 hq2
  rw [hqlen, ← hlen] at hbound
  -- ((p.length + 1 : ℕ) : ℕ∞) ≤ (p.length : ℕ∞)
  -- but p.length is finite (it's a ℕ), so p.length + 1 ≤ p.length is impossible.
  have : (p.length + 1 : ℕ) ≤ p.length := by exact_mod_cast hbound
  omega

/-- There exists a maximal chain of length equal to `topCodim Y Y'`. -/
lemma exists_maximalChain_length_eq_topCodim {X : Type*} [TopologicalSpace X]
    (Y Y' : IrreducibleCloseds X) (hYY' : Y ≤ Y') (h : topCodim Y Y' ≠ ⊤) :
    ∃ p : LTSeries (IrreducibleCloseds X),
      IsMaximalChain p Y Y' ∧ (p.length : ℕ∞) = topCodim Y Y' := by
  obtain ⟨p, hp1, hp2, hlen⟩ := exists_chain_length_eq_topCodim Y Y' hYY' h
  exact ⟨p, isMaximalChain_of_length_eq_topCodim Y Y' p hp1 hp2 hlen, hlen⟩

/-- Concatenating a maximal chain from `Y` to `Y'` with a maximal chain from `Y'` to `Y''` gives
a maximal chain from `Y` to `Y''`, whose length is the sum of the two lengths. -/
lemma isMaximalChain_smash {X : Type*} [TopologicalSpace X]
    (Y Y' Y'' : IrreducibleCloseds X)
    (p₁ p₂ : LTSeries (IrreducibleCloseds X))
    (h₁ : IsMaximalChain p₁ Y Y') (h₂ : IsMaximalChain p₂ Y' Y'') :
    ∃ p : LTSeries (IrreducibleCloseds X),
      IsMaximalChain p Y Y'' ∧ p.length = p₁.length + p₂.length := by
  obtain ⟨hh1, hl1, hcov1⟩ := h₁
  obtain ⟨hh2, hl2, hcov2⟩ := h₂
  have hconnect : p₁.last = p₂.head := hl1.trans hh2.symm
  refine ⟨p₁.smash p₂ hconnect, ?_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [RelSeries.head_smash]; exact hh1
  · rw [RelSeries.last_smash]; exact hl2
  · intro i
    -- index i : Fin (p₁.length + p₂.length); split via Fin.addCases
    refine Fin.addCases (motive := fun i => (p₁.smash p₂ hconnect) i.castSucc ⋖
        (p₁.smash p₂ hconnect) i.succ) ?_ ?_ i
    · intro j
      have := hcov1 j
      rw [RelSeries.smash_castAdd, RelSeries.smash_succ_castAdd]
      exact this
    · intro j
      have := hcov2 j
      rw [RelSeries.smash_natAdd, RelSeries.smash_succ_natAdd]
      exact this

/-- In a catenary space, codimension is additive along a triple `Y ≤ Y' ≤ Y''` of irreducible
closed subsets. -/
@[ega "0 14.3.2" "Direction (a) ⇒ (b)"]
lemma topCodim_additive_of_catenary {X : Type*} [TopologicalSpace X]
    (hX : IsCatenarySpace X) (Y Y' Y'' : IrreducibleCloseds X)
    (h1 : Y ≤ Y') (h2 : Y' ≤ Y'') :
    topCodim Y Y'' = topCodim Y Y' + topCodim Y' Y'' := by
  have hYY'' : Y ≤ Y'' := h1.trans h2
  have hf1 : topCodim Y Y' ≠ ⊤ := (hX Y Y' h1).1
  have hf2 : topCodim Y' Y'' ≠ ⊤ := (hX Y' Y'' h2).1
  obtain ⟨p₁, hmax1, hlen1⟩ :=
    exists_maximalChain_length_eq_topCodim Y Y' h1 hf1
  obtain ⟨p₂, hmax2, hlen2⟩ :=
    exists_maximalChain_length_eq_topCodim Y' Y'' h2 hf2
  obtain ⟨p, hmaxp, hlenp⟩ :=
    isMaximalChain_smash Y Y' Y'' p₁ p₂ hmax1 hmax2
  have hp : (p.length : ℕ∞) = topCodim Y Y'' :=
    (hX Y Y'' hYY'').2 p hmaxp
  rw [hlenp] at hp
  push_cast at hp
  rw [← hlen1, ← hlen2]
  exact hp.symm

