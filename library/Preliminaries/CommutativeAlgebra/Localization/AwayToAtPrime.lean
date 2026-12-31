/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/AwayToAtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# From the localization at an element to the localization at a prime

Let `p` be a prime of `R`. For `f ∉ p` there is a map `R_f → R_p`. If `R` is reduced and only
finitely many minimal primes are not contained in `p`, then this map is injective for some `f`.

## References

* [Stacks Project, Tag 0BX1](https://stacks.math.columbia.edu/tag/0BX1)
-/

@[expose] public section

/-- The canonical map `R_f → R_p` for `f ∉ p`. -/
@[ega "0 1.5.1" "special case"]
noncomputable def localizationAwayToAtPrime {R : Type*} [CommSemiring R] (f : R) (p : Ideal R)
    [p.IsPrime] (hf : f ∉ p) : Localization.Away f →+* Localization.AtPrime p :=
  IsLocalization.map (M := Submonoid.powers f) (T := p.primeCompl)
    (Localization.AtPrime p) (RingHom.id R)
    (Submonoid.powers_le.mpr hf)

/-- The canonical map `R_f → R_p` is injective exactly when every element killed in
`R_p` is annihilated by a power of `f`. -/
theorem localizationAwayToAtPrime_injective_iff {R : Type*} [CommRing R] {f : R} {p : Ideal R}
    [p.IsPrime] (hf : f ∉ p) :
    Function.Injective (localizationAwayToAtPrime f p hf) ↔
      ∀ a : R, algebraMap R (Localization.AtPrime p) a = 0 → ∃ n : ℕ, f ^ n * a = 0 := by
  have key (a : R) : localizationAwayToAtPrime f p hf (algebraMap R (Localization.Away f) a) =
      algebraMap R (Localization.AtPrime p) a := by
    rw [localizationAwayToAtPrime, IsLocalization.map_eq, RingHom.id_apply]
  refine ⟨fun hinj a ha ↦ ?_, fun H ↦ IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers f) _ _ fun a ha ↦ ?_⟩
  · rw [← key, ← map_zero (localizationAwayToAtPrime f p hf)] at ha
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ a).1 (hinj ha)
    exact ⟨n, hn⟩
  · obtain ⟨n, hn⟩ := H a (by rwa [← key])
    exact (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ a).2
      ⟨⟨f ^ n, pow_mem (Submonoid.mem_powers f) n⟩, hn⟩

/-- An element of `R` maps to zero in `R_p` iff it is killed by some element outside `p`. -/
private theorem algebraMap_atPrime_eq_zero_iff {R : Type*} [CommRing R] {p : Ideal R}
    [p.IsPrime] (a : R) :
    algebraMap R (Localization.AtPrime p) a = 0 ↔ ∃ s : R, s ∉ p ∧ s * a = 0 :=
  (IsLocalization.map_eq_zero_iff p.primeCompl _ a).trans
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, m.2, hm⟩, fun ⟨s, hs, hsa⟩ ↦ ⟨⟨s, hs⟩, hsa⟩⟩

/-- Let `R` be reduced with finitely many minimal primes that are not contained in `p`. Then
`R_f → R_p` is injective for some `f ∉ p`. -/
@[stacks 0BX1 "(3)"]
theorem exists_injective_localizationAwayToAtPrime_of_isReduced_finite_minimalPrimes
    {R : Type*} [CommRing R] [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hfin : {q ∈ minimalPrimes R | ¬ q ≤ p}.Finite) :
    ∃ f : R, ∃ hf : f ∉ p, Function.Injective (localizationAwayToAtPrime f p hf) := by
  obtain ⟨f, hfT, hfp⟩ : ∃ f ∈ hfin.toFinset.inf id, f ∉ p := by
    by_contra H
    push Not at H
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 H
    exact (hfin.mem_toFinset.1 hq).2 hqp
  refine ⟨f, hfp, (localizationAwayToAtPrime_injective_iff hfp).2 fun a ha ↦ ⟨1, ?_⟩⟩
  obtain ⟨s, hs, hsa⟩ := (algebraMap_atPrime_eq_zero_iff a).1 ha
  have : f ^ 1 * a ∈ sInf (⊥ : Ideal R).minimalPrimes := Ideal.mem_sInf.2 fun q hq ↦ by
    have hq' : q.IsPrime := Ideal.IsMinimalPrime.isPrime hq
    by_cases hqp : q ≤ p
    · exact Ideal.mul_mem_left q _ ((hq'.mem_or_mem (hsa ▸ q.zero_mem)).resolve_left
        fun h ↦ hs (hqp h))
    · exact Ideal.mul_mem_right _ q (q.pow_mem_of_mem (Finset.inf_le (f := id)
        (hfin.mem_toFinset.2 ⟨hq, hqp⟩) hfT) 1 one_pos)
  rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at this
