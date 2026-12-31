/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/UniquePrimeOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Localization at a prime with one prime above it

## Main results

* `isLocalization_primeCompl_of_forall_eq`: let `q` be the only prime of `S` over the prime `p` of
  `R`. Suppose that `R → S` satisfies going up, or that it satisfies going down and is injective on
  spectra. Then `S_p = S_q`.

## References

* [Stacks Project, Tag 00EA](https://stacks.math.columbia.edu/tag/00EA)
-/

@[expose] public section

open scoped Pointwise

private theorem isUnit_algebraMap_of_mem_primeCompl {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (key : ∀ q' : Ideal S, q'.IsPrime → q'.under R ≤ p → q' ≤ q) :
    ∀ r ∈ q.primeCompl, IsUnit
      (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) r) := by
  intro n hn
  by_contra hnu
  have hne :
      (Ideal.span {algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) n}
        : Ideal _) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact hnu
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have : m.IsPrime := hm.isPrime
  set q' : Ideal S :=
    Ideal.comap (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))) m
    with hq'def
  have hq'p : q'.IsPrime := inferInstance
  have hn_in : n ∈ q' :=
    hle (Ideal.subset_span (Set.mem_singleton _))
  have hsub : q'.under R ≤ p := by
    intro r hr
    by_contra hrp
    have hMmem :
        algebraMap R S r ∈ Algebra.algebraMapSubmonoid S p.primeCompl := ⟨r, hrp, rfl⟩
    have hunit :
        IsUnit (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))
          (algebraMap R S r)) :=
      IsLocalization.map_units _ ⟨algebraMap R S r, hMmem⟩
    have hmem :
        algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))
          (algebraMap R S r) ∈ m := hr
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hmem hunit)
  exact hn (key q' hq'p hsub hn_in)

/-- Let `q` be the only prime of `S` over the prime `p` of `R`. Suppose that `R → S` satisfies going
up, or that it satisfies going down and is injective on spectra. Then the localization of `S` at the
image of `R ∖ p` is a localization at the complement of `q`. -/
@[stacks 00EA]
theorem isLocalization_primeCompl_of_forall_eq
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (huniq : ∀ q' : Ideal S, q'.IsPrime → q'.LiesOver p → q' = q)
    (h2 :
      (∀ (p₁ p₂ : Ideal R) (q₁ : Ideal S), p₁.IsPrime → p₂.IsPrime → q₁.IsPrime →
          p₁ ≤ p₂ → q₁.under R = p₁ →
            ∃ q₂ : Ideal S, q₂.IsPrime ∧ q₁ ≤ q₂ ∧ q₂.under R = p₂) ∨
      (Algebra.HasGoingDown R S ∧
        ∀ (q₁ q₂ : Ideal S), q₁.IsPrime → q₂.IsPrime →
          q₁.under R = q₂.under R → q₁ = q₂)) :
    IsLocalization q.primeCompl
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) := by
  have key : ∀ q' : Ideal S, q'.IsPrime → q'.under R ≤ p → q' ≤ q := by
    intro q' hq'p hsub
    have hp'p : (q'.under R).IsPrime := inferInstance
    rcases h2 with hgu | ⟨hgd, hone⟩
    · obtain ⟨q₂, hq₂p, hq'le, hq₂over⟩ :=
        hgu (q'.under R) p q' hp'p ‹p.IsPrime› hq'p hsub rfl
      exact huniq q₂ hq₂p ⟨hq₂over.symm⟩ ▸ hq'le
    · obtain ⟨P, hPle, hPp, hPover⟩ :=
        Ideal.exists_ideal_le_liesOver_of_le (p := q'.under R) (q := p) q hsub
      exact hone P q' hPp hq'p (P.over_def (q'.under R)).symm ▸ hPle
  have h_le : Algebra.algebraMapSubmonoid S p.primeCompl ≤ q.primeCompl := fun _ hx ↦
    Set.disjoint_left.mp (Ideal.disjoint_primeCompl_of_liesOver (C := S) (p := p) (𝔓 := q)) hx
  have h_units : ∀ r ∈ q.primeCompl,
      IsUnit (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) r) :=
    isUnit_algebraMap_of_mem_primeCompl p q key
  exact IsLocalization.of_le (M := Algebra.algebraMapSubmonoid S p.primeCompl)
    q.primeCompl h_le h_units
