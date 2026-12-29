/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullDimension/IntegralExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Ideal.HasGoingUp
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
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension of integral extensions

## Main results

* `Algebra.IsIntegral.ringKrullDim_eq`: `dim S = dim R` for `R ⊆ S` integral.

## References

* [Stacks Project, Tag 00OK](https://stacks.math.columbia.edu/tag/00OK)
-/

@[expose] public section

namespace DCAG.KrullDimension.IntegralExtension

open Order

/-- If every chain in `α` is matched in length by a chain in `β`, then `krullDim α ≤ krullDim β`.
This is the companion of `Order.krullDim_le_of_strictMono` for a comparison that is not given by a
strictly monotone map `α → β`. -/
private theorem krullDim_le_of_forall_exists_length_le {α β : Type*} [Preorder α] [Preorder β]
    (h : ∀ p : LTSeries α, ∃ q : LTSeries β, p.length ≤ q.length) :
    krullDim α ≤ krullDim β := by
  rw [Order.krullDim]
  refine iSup_le fun p ↦ ?_
  obtain ⟨q, hq⟩ := h p
  exact le_trans (by exact_mod_cast hq) q.length_le_krullDim

/-- **Chain lifting for going up.** If `S` is an `R`-algebra satisfying going up whose induced map
`Spec(S) → Spec(R)` is surjective, then every chain of primes of `R` is the contraction of a chain
of primes of `S` of the same length, ending over the end of the given chain. -/
private theorem exists_ltSeries_comap_last_eq_of_hasGoingUp {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingUp R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = p.length ∧
      PrimeSpectrum.comap (algebraMap R S) q.last = p.last := by
  induction hn : p.length generalizing p with
  | zero =>
    obtain ⟨x, hx⟩ := hsurj p.last
    exact ⟨RelSeries.singleton _ x, by simp, hx⟩
  | succ n ih =>
    obtain ⟨q, hq, hql⟩ := ih p.eraseLast (by simp [hn])
    have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last (by omega)
    have : q.last.asIdeal.LiesOver p.eraseLast.last.asIdeal := ⟨by rw [← hql]; rfl⟩
    have : p.last.asIdeal.IsPrime := p.last.isPrime
    obtain ⟨Q, hQlt, hQp, hQo⟩ := Ideal.exists_ideal_gt_liesOver_of_lt
      (q := p.last.asIdeal) q.last.asIdeal ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).2 hlt)
    refine ⟨q.snoc ⟨Q, hQp⟩ ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).1 hQlt), ?_, ?_⟩
    · rw [RelSeries.snoc_length, hq]
    · rw [RelSeries.last_snoc]; exact PrimeSpectrum.ext hQo.over.symm

/-- **Stacks 00OH** for going up: if `S` is an `R`-algebra satisfying going up whose induced map
`Spec(S) → Spec(R)` is surjective, then `dim(R) ≤ dim(S)`. -/
@[ega "IV 5.4.3" "dim(A) ≤ dim(B)"]
private theorem ringKrullDim_le_of_comap_surjective (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingUp R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    ringKrullDim R ≤ ringKrullDim S :=
  krullDim_le_of_forall_exists_length_le fun p ↦ by
    obtain ⟨q, hq, -⟩ := exists_ltSeries_comap_last_eq_of_hasGoingUp hsurj p
    exact ⟨q, hq.ge⟩

/-- **Stacks 00OJ.** If `S` is an integral `R`-algebra then `dim(S) ≤ dim(R)`: contraction along an
integral ring map is strictly monotone on primes. No injectivity is needed. -/
@[ega "0 16.1.5", ega "IV 5.4.3" "dim(B) ≤ dim(A)"]
private theorem ringKrullDim_le_of_isIntegral (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    fun _ _ h ↦ Ideal.IsIntegral.under_lt_under h

/-- **Stacks 00OK.** If `S` is an integral `R`-algebra whose structure map `R → S` is injective
(for instance an integral ring extension `R ⊆ S`), then `R` and `S` have the same Krull
dimension. -/
@[stacks 00OK "The source's ring inclusion `R ⊆ S` is stated as an `R`-algebra `S` with
`algebraMap R S` injective, spelled `FaithfulSMul R S`.", ega "0 16.1.5"
  "ρ injective case", ega "IV 5.4.3" "more general"]
public theorem _root_.Algebra.IsIntegral.ringKrullDim_eq (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R = ringKrullDim S :=
  le_antisymm
    (ringKrullDim_le_of_comap_surjective R S (Algebra.IsIntegral.comap_surjective R S))
    (ringKrullDim_le_of_isIntegral R S)

end DCAG.KrullDimension.IntegralExtension

@[expose] public section

end
