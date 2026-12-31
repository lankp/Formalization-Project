/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AssociatedPrime/Injective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules, docstrings.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.Module

/-!
# Injectivity at the associated primes

Let $R$ be a Noetherian ring and $\varphi : M \to N$ a map of $R$-modules. If for every prime ideal
$\mathfrak p$ the localized map $\varphi_{\mathfrak p}$ is injective or $\mathfrak p$ is not
associated to $M$, then $\varphi$ is injective.

## Main results

* `injective_of_injective_localized_at_associatedPrimes`: the statement above.

## References

* [Stacks Project, Tag 0AV7](https://stacks.math.columbia.edu/tag/0AV7)
-/

@[expose] public section

variable {R : Type*} [CommRing R] [IsNoetherianRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Stacks Tag 0AV7. If for every prime ideal `p` of the Noetherian ring `R` either
the localized map `φ_p : M_p → N_p` is injective or `p` is not an associated prime
of `M`, then `φ : M → N` is injective. -/
@[stacks 0AV7]
theorem injective_of_injective_localized_at_associatedPrimes (φ : M →ₗ[R] N)
    (h : ∀ p : Ideal R, [p.IsPrime] →
      Function.Injective (LocalizedModule.map p.primeCompl φ) ∨ p ∉ associatedPrimes R M) :
    Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hk
  set K := LinearMap.ker φ
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hk
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R K
  have hpM : p ∈ associatedPrimes R M :=
    associatedPrimes.subset_of_injective (Submodule.injective_subtype K) hp
  obtain ⟨hprime, x, hx⟩ := hp
  rcases h p with hinj | hnot
  · have hxker : φ (x : M) = 0 := LinearMap.mem_ker.mp x.prop
    have hmkzero : (LocalizedModule.mk (x : M) 1 : LocalizedModule p.primeCompl M) = 0 :=
      (LinearMap.map_eq_zero_iff _ hinj).mp <| by
        rw [LocalizedModule.map_mk, hxker, LocalizedModule.zero_mk]
    rw [← LocalizedModule.zero_mk (1 : p.primeCompl), LocalizedModule.mk_eq] at hmkzero
    obtain ⟨u, hu⟩ := hmkzero
    simp only [one_smul, smul_zero] at hu
    have hcolon : (u : R) ∈ (⊥ : Submodule R K).colon {x} := by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      apply Submodule.injective_subtype K
      simp only [SetLike.val_smul, K.subtype_apply]
      exact hu
    exact Ideal.mem_primeCompl_iff.mp u.prop (hx.ge (Ideal.le_radical hcolon))
  · exact hnot hpM
