/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NoetherNormalization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension of integral extensions, for Noether normalization at a point

## Main results

* `ringKrullDim_eq_of_injective_isIntegral`: `dim R = dim T` for an injective integral ring map
  `R → T`.
-/

@[expose] public section

open Algebra

/-- Going up for chains: over an integral extension `R → T` whose map on spectra is
surjective, every chain of primes of `R` lifts to a chain of the same length in `T`. -/
theorem exists_ltSeries_lift_of_isIntegral {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Algebra.IsIntegral R T]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R T)))
    (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum T),
      q.length = p.length ∧ PrimeSpectrum.comap (algebraMap R T) q.last = p.last := by
  obtain ⟨n, hn⟩ : ∃ n, p.length = n := ⟨_, rfl⟩
  induction n generalizing p with
  | zero =>
    obtain ⟨Q, hQ⟩ := hsurj p.last
    exact ⟨RelSeries.singleton _ Q, by simp [hn], hQ⟩
  | succ m ih =>
    have hlen0 : p.length ≠ 0 := by lia
    obtain ⟨q', hq'len, hq'last⟩ := ih p.eraseLast (by simp [hn])
    have hrel : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen0
    have hle : Ideal.comap (algebraMap R T) q'.last.asIdeal ≤ p.last.asIdeal := by
      rw [← PrimeSpectrum.comap_asIdeal, hq'last]
      exact hrel.le
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.last.asIdeal q'.last.asIdeal hle
    let Qp : PrimeSpectrum T := ⟨Q, hQprime⟩
    have hcomapQp : PrimeSpectrum.comap (algebraMap R T) Qp = p.last := PrimeSpectrum.ext hQcomap
    have hltQp : q'.last < Qp := by
      refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne hQge fun heq ↦ ?_)
      have hcc : PrimeSpectrum.comap (algebraMap R T) q'.last =
          PrimeSpectrum.comap (algebraMap R T) Qp :=
        PrimeSpectrum.ext (congrArg (Ideal.comap (algebraMap R T)) heq)
      rw [hq'last, hcomapQp] at hcc
      exact hrel.ne hcc
    exact ⟨q'.snoc Qp hltQp, by simp [hq'len, hn], by rwa [RelSeries.last_snoc]⟩

/-- An injective integral ring homomorphism `f : R →+* T` preserves Krull dimension:
`ringKrullDim R = ringKrullDim T`. -/
@[ega "0 16.1.5", ega "0 16.1.6" "Case where B is local", ega "IV 5.4.3" "more general"]
theorem ringKrullDim_eq_of_injective_isIntegral
    {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim R = ringKrullDim T := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R T := ⟨hint⟩
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · obtain ⟨q, hqlen, _⟩ := exists_ltSeries_lift_of_isIntegral (hint.comap_surjective hinj) p
    rw [← hqlen]
    exact Order.LTSeries.length_le_krullDim q
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) fun x y hxy ↦ ?_
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hxy ⊢
    have : x.asIdeal.IsPrime := x.isPrime
    exact Ideal.IsIntegral.under_lt_under hxy

/-! ### The substitution -/
