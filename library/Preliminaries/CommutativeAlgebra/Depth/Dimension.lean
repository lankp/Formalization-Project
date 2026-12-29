/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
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
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
# Depth and dimension

## Main results

* `Module.depth_le_ringKrullDim`: `depth_𝔪(R) ≤ dim R` for a local ring `R`.
* `Module.depth_le_supportDim`: `depth_I(M) ≤ dim Supp(M)` for a finite module `M` with `IM ≠ M`.
* `Module.depth_lt_top`: `depth_I(M)` is finite if moreover `R` is Noetherian.

## References

* [Stacks Project, Tag 00LK](https://stacks.math.columbia.edu/tag/00LK)
* [Stacks Project, Tag 0AUJ](https://stacks.math.columbia.edu/tag/0AUJ)
-/

@[expose] public section

@[expose] public section

namespace DCAG.Depth.SupportDimBound

open RingTheory Sequence

/-- A weakly `M`-regular sequence of length `r` drops the dimension of the support by at least
`r`: `dim Supp(M/(f₁, …, f_r)M) + r ≤ dim Supp(M)`. This is the inequality half of
`Module.supportDim_add_length_eq_supportDim_of_isRegular`, for a weakly regular sequence and
without the hypotheses that `R` be Noetherian local. -/
private theorem supportDim_add_length_le_supportDim_of_isWeaklyRegular {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (rs : List R)
    (reg : IsWeaklyRegular M rs) :
    Module.supportDim R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) + rs.length ≤
      Module.supportDim R M := by
  induction rs generalizing M with
  | nil =>
      simp only [List.length_nil, Nat.cast_zero, add_zero]
      refine le_of_eq (Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot _ ?_))
      simp
  | cons x rs' ih =>
      obtain ⟨hx, hrs'⟩ := (isWeaklyRegular_cons_iff M x rs').mp reg
      have hstep : Module.supportDim R (QuotSMulTop x M) + 1 ≤ Module.supportDim R M :=
        Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes
          fun _ => hx.notMem_of_mem_minimalPrimes
      have he : Module.supportDim R (M ⧸ (Ideal.ofList (x :: rs') • ⊤ : Submodule R M)) =
          Module.supportDim R
            (QuotSMulTop x M ⧸ (Ideal.ofList rs' • ⊤ : Submodule R (QuotSMulTop x M))) :=
        Module.supportDim_eq_of_equiv
          (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs')
      rw [he, List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact le_trans (add_le_add (ih (M := QuotSMulTop x M) hrs') le_rfl) hstep

/-- To bound `depth_I(M)` by `n` when `I • M ≠ M`, it suffices to bound the length of every
`M`-regular sequence in `I`. -/
private theorem depth_le_of_forall_isRegular_length_le {R : Type*} [CommRing R] {I : Ideal R}
    {M : Type*} [AddCommGroup M] [Module R M] (hI : I • (⊤ : Submodule R M) ≠ ⊤) {n : ℕ∞}
    (h : ∀ rs : List R, (∀ r ∈ rs, r ∈ I) → IsRegular M rs → (rs.length : ℕ∞) ≤ n) :
    Module.depth R I M ≤ n := by
  rw [Module.depth, ite_eq_right_of_eq_false _ _ (eq_false hI)]
  exact iSup₂_le fun rs hrs => h rs hrs.1 hrs.2

/-- **Depth is at most the dimension of the support.** If `M` is a finite `R`-module and `I` is
an ideal of `R` with `I • M ≠ M`, then `depth_I(M) ≤ dim(Supp(M))`. For `R` Noetherian local,
`I` the maximal ideal and `M` nonzero, this is `depth(M) ≤ dim(Supp(M))`. -/
@[stacks 00LK, ega "0 16.4.5" "(16.4.5.1)"]
public theorem _root_.Module.depth_le_supportDim (R : Type*) [CommRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (hI : I • (⊤ : Submodule R M) ≠ ⊤) :
    (Module.depth R I M : WithBot ℕ∞) ≤ Module.supportDim R M := by
  have hM : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with h | h
    · exact absurd (Subsingleton.elim _ _) hI
    · exact h
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (Module.supportDim_ne_bot_of_nontrivial R M)
  -- `I • M ≠ M` puts `depth_I(M)` in the supremum branch of its definition.
  rw [← hd, WithBot.coe_le_coe]
  refine depth_le_of_forall_isRegular_length_le hI fun rs hmem hreg => ?_
  -- `(f₁, …, f_r)M ≤ I • M ≠ M`, so the quotient by the sequence is nonzero.
  have hle : Ideal.ofList rs • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) :=
    Submodule.smul_mono_left (Ideal.span_le.mpr hmem)
  have hne : Ideal.ofList rs • (⊤ : Submodule R M) ≠ ⊤ :=
    fun h => hI (top_le_iff.mp (h.symm.trans_le hle))
  have hnt : Nontrivial (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) :=
    Submodule.Quotient.nontrivial_iff.mpr hne
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp
    (Module.supportDim_ne_bot_of_nontrivial R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)))
  have hkey :=
    supportDim_add_length_le_supportDim_of_isWeaklyRegular rs hreg.toIsWeaklyRegular
  rw [← ha, ← hd] at hkey
  -- The quotient has nonempty support, so its dimension is at least `0`.
  have h0 : (0 : WithBot ℕ∞) ≤ (a : WithBot ℕ∞) := by
    rw [← WithBot.coe_zero]
    exact WithBot.coe_le_coe.mpr zero_le
  refine WithBot.coe_le_coe.mp (le_trans ?_ hkey)
  rw [← zero_add ((rs.length : ℕ∞) : WithBot ℕ∞)]
  exact add_le_add h0 le_rfl

end DCAG.Depth.SupportDimBound

end

namespace Module

/-- **Depth is at most the Krull dimension**: for a local ring `R`, the `𝔪`-depth of `R` is at
most the Krull dimension of `R`. This is `depth_le_supportDim` read at `I = 𝔪` and `M = R`: the
hypothesis `I • M ≠ M` becomes `𝔪 ≠ ⊤`, and `dim Supp(R) = dim R` is
`supportDim_self_eq_ringKrullDim`. Like `depth_le_supportDim` it needs no Noetherian
hypothesis. -/
@[ega "IV 5.7.3" "F = O_X"]
public theorem depth_le_ringKrullDim (R : Type*) [CommRing R] [IsLocalRing R] :
    (depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [← supportDim_self_eq_ringKrullDim]
  refine depth_le_supportDim R _ R ?_
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top

end Module

@[expose] public section

namespace DCAG.Depth.Finiteness

open RingTheory Sequence PrimeSpectrum

/-- A weakly `M`-regular sequence `f₁, …, f_r` all of whose terms lie in a prime `𝔭` of the
support of a finite module `M` cuts a strictly decreasing chain of `r` primes of `Supp(M)` out
of `𝔭`: there is `𝔮 ∈ Supp(M)` with `r + height 𝔮 ≤ height 𝔭`. In particular `r ≤ height 𝔭`.

This is the height analogue of `Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes`,
iterated over the sequence: the successive quotients `M/(f₁, …, f_i)M` all have `𝔭` in their
support, and a prime of `Supp(M/(f₁, …, f_i)M)` contains `fᵢ`, which is a nonzerodivisor on
`M/(f₁, …, f_{i-1})M` and hence lies in no minimal prime of the annihilator of that module. -/
private theorem exists_mem_support_length_add_height_le_of_isWeaklyRegular {R : Type*}
    [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (rs : List R)
    (reg : IsWeaklyRegular M rs) (p : PrimeSpectrum R) (hp : p ∈ Module.support R M)
    (hrs : ∀ r ∈ rs, r ∈ p.asIdeal) :
    ∃ q ∈ Module.support R M, (rs.length : ℕ∞) + q.asIdeal.height ≤ p.asIdeal.height := by
  induction rs generalizing M with
  | nil => exact ⟨p, hp, by simp⟩
  | cons x rs' ih =>
      obtain ⟨hx, hrs'⟩ := (isWeaklyRegular_cons_iff M x rs').mp reg
      have hxp : x ∈ p.asIdeal := hrs x List.mem_cons_self
      -- `𝔭` is in the support of `M/xM`, as it contains `x` and lies in `Supp(M)`.
      have hp' : p ∈ Module.support R (QuotSMulTop x M) := by
        rw [Module.support_quotSMulTop]
        exact ⟨hp, by simpa using hxp⟩
      obtain ⟨q, hq, hle⟩ := ih (M := QuotSMulTop x M) hrs' hp'
        fun r hr => hrs r (List.mem_cons_of_mem _ hr)
      rw [Module.support_quotSMulTop] at hq
      obtain ⟨hqM, hxq'⟩ := hq
      have hxq : x ∈ q.asIdeal := by simpa using hxq'
      -- `𝔮` contains `x`, so it is not a minimal prime of the annihilator of `M`.
      obtain ⟨r, hrm, hrq⟩ :=
        Ideal.exists_minimalPrimes_le (Module.mem_support_iff_of_finite.mp hqM)
      have hrp : r.IsPrime := hrm.isPrime
      have hlt : r < q.asIdeal :=
        lt_of_le_of_ne hrq fun h => hx.notMem_of_mem_minimalPrimes hrm (by rw [h]; exact hxq)
      refine ⟨⟨r, hrp⟩, Module.mem_support_iff_of_finite.mpr hrm.1.2, ?_⟩
      have hstep : r.height + 1 ≤ q.asIdeal.height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have hcast : ((x :: rs').length : ℕ∞) + r.height = (rs'.length : ℕ∞) + (r.height + 1) := by
        rw [List.length_cons]; push_cast; ring
      rw [hcast]
      exact le_trans (add_le_add le_rfl hstep) hle

/-- **Depth along an ideal is finite over a Noetherian ring.** If `R` is Noetherian, `M` is a
finite `R`-module and `I` is an ideal of `R` with `I • M ≠ M`, then `depth_I(M) < ∞`; that is,
the lengths of the `M`-regular sequences contained in `I` are bounded. The hypothesis
`I • M ≠ M` also forces `M ≠ 0`. -/
@[stacks 0AUJ]
public theorem _root_.Module.depth_lt_top (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hI : I • (⊤ : Submodule R M) ≠ ⊤) :
    Module.depth R I M < ⊤ := by
  -- `M/IM` is nonzero, so `Supp(M/IM) = Supp(M) ∩ Z(I)` provides a prime `𝔭 ⊇ I` of `Supp(M)`.
  have hnt : Nontrivial (M ⧸ (I • ⊤ : Submodule R M)) :=
    Submodule.Quotient.nontrivial_iff.mpr hI
  obtain ⟨p, hp⟩ :=
    Module.nonempty_support_of_nontrivial (R := R) (M := M ⧸ (I • ⊤ : Submodule R M))
  rw [Module.support_quotient I] at hp
  obtain ⟨hpM, hpI⟩ := hp
  have hIp : I ≤ p.asIdeal := fun _ hx => hpI hx
  have hbd : Module.depth R I M ≤ p.asIdeal.height := by
    refine DCAG.Depth.SupportDimBound.depth_le_of_forall_isRegular_length_le hI
      fun rs hmem hreg => ?_
    obtain ⟨q, -, hle⟩ := exists_mem_support_length_add_height_le_of_isWeaklyRegular rs
      hreg.toIsWeaklyRegular p hpM fun r hr => hIp (hmem r hr)
    exact le_trans le_self_add hle
  exact lt_of_le_of_lt hbd Ideal.height_lt_top_of_isPrime

end DCAG.Depth.Finiteness

end

namespace Module

end Module
