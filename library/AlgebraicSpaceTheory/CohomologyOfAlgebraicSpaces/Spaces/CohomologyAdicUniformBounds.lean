/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyAdicUniformBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Algebra.Operations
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
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Categories.Abelian.InverseSystemModuleCat
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees

/-!
# Uniform bounds for a tower of modules

The two statements are the algebra in the proof of the theorem on formal functions: `M` is the
cohomology of `ℱ`, `Λ n` that of `I ⁿ ℱ`, `Q n` that of `ℱ / I ⁿ ℱ`, and `L n` the next cohomology
of `I ⁿ ℱ`.

## References

* [Stacks Project, Tag 08AX](https://stacks.math.columbia.edu/tag/08AX)
* [Stacks Project, Tag 08AY](https://stacks.math.columbia.edu/tag/08AY)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace DCAG.AdicCohomologyBound

section Tower

variable {A : Type*} [CommRing A] (I : Ideal A) {M : Type*} [AddCommGroup M] [Module A M]

/-- Suppose that `ker (π n) ⊆ im (ι n)` for all `n`, and `im (ι n) ⊆ I ^ (n - c) M` for `n ≥ c`.
Then `ker (π n) ⊆ I ^ (n - c) M` for `n ≥ c`. -/
theorem ker_le_pow_smul_top {Λ : ℕ → Type*} [∀ n, AddCommGroup (Λ n)] [∀ n, Module A (Λ n)]
    {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (ι : ∀ n, Λ n →ₗ[A] M) (π : ∀ n, M →ₗ[A] Q n) (c : ℕ)
    (hexactM : ∀ n, LinearMap.ker (π n) ≤ LinearMap.range (ι n))
    (hι : ∀ n, c ≤ n → LinearMap.range (ι n) ≤ I ^ (n - c) • (⊤ : Submodule A M)) :
    ∀ n, c ≤ n → LinearMap.ker (π n) ≤ I ^ (n - c) • (⊤ : Submodule A M) :=
  fun n hn ↦ (hexactM n).trans (hι n hn)

/-- Let `A` be Noetherian and the `L n` finite. Suppose that the maps `π`, `δ` and the transition
maps are compatible, that `ker (δ n) ⊆ im (π n)`, that `I ^ n` annihilates `Q n`, and that the image
of `L k ⟶ L n` lies in `I ^ (k - n - c) L n`. Then for each `n` the image of `Q k ⟶ Q n` is that of
`M` for all large `k`. -/
theorem exists_range_transition_eq_range_proj [IsNoetherianRing A]
    {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    {L : ℕ → Type*} [∀ n, AddCommGroup (L n)] [∀ n, Module A (L n)]
    (π : ∀ n, M →ₗ[A] Q n) (T : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m)
    (δ : ∀ n, Q n →ₗ[A] L n) (U : ∀ m n : ℕ, m ≤ n → L n →ₗ[A] L m) (c : ℕ)
    (hfin : ∀ n, Module.Finite A (L n))
    (hπ : ∀ (m n : ℕ) (h : m ≤ n), (T m n h).comp (π n) = π m)
    (hladder : ∀ (m n : ℕ) (h : m ≤ n), (δ m).comp (T m n h) = (U m n h).comp (δ n))
    (hexact : ∀ n, LinearMap.ker (δ n) ≤ LinearMap.range (π n))
    (hann : ∀ n, I ^ n • (⊤ : Submodule A (Q n)) = ⊥)
    (hU : ∀ (n k : ℕ) (h : n ≤ k), n + c ≤ k →
      LinearMap.range (U n k h) ≤ I ^ (k - n - c) • (⊤ : Submodule A (L n)))
    (n : ℕ) :
    ∃ c₂ : ℕ, n ≤ c₂ ∧ ∀ (k : ℕ) (h : n ≤ k), c₂ ≤ k →
      LinearMap.range (T n k h) = LinearMap.range (π n) := by
  have := hfin n
  obtain ⟨c₃, hc₃⟩ := Ideal.exists_pow_inf_eq_pow_smul (M := L n) I (LinearMap.range (δ n))
  refine ⟨2 * n + c + c₃, by lia, fun k h hk ↦ le_antisymm ?_ ?_⟩
  · rintro x ⟨y, rfl⟩
    have hcomm : (δ n) ((T n k h) y) = (U n k h) ((δ k) y) := by
      simpa using LinearMap.congr_fun (hladder n k h) y
    have hmem : (δ n) ((T n k h) y) ∈
        LinearMap.range (δ n) ⊓ I ^ (k - n - c) • (⊤ : Submodule A (L n)) := by
      refine Submodule.mem_inf.2 ⟨⟨_, rfl⟩, ?_⟩
      rw [hcomm]
      exact hU n k h (by lia) ⟨_, rfl⟩
    have hbot : I ^ (k - n - c - c₃) • (⊤ : Submodule A (Q n)) = ⊥ :=
      le_antisymm (le_trans (Submodule.smul_mono (Ideal.pow_le_pow_right (by lia)) le_rfl)
        (hann n).le) bot_le
    have hzero : (δ n) ((T n k h) y) = 0 := by
      have hmap := range_inf_smul_top_le_map_smul_top (δ n) I c₃ (k - n - c)
        (hc₃ (k - n - c) (by lia)) hmem
      rwa [hbot, Submodule.map_bot, Submodule.mem_bot] at hmap
    exact hexact n (LinearMap.mem_ker.2 hzero)
  · rintro x ⟨z, rfl⟩
    exact ⟨(π k) z, by simpa using LinearMap.congr_fun (hπ n k h) z⟩

end Tower

end DCAG.AdicCohomologyBound
