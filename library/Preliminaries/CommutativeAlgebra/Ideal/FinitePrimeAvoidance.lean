/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/FinitePrimeAvoidance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Prime avoidance for elements

## Main results

* `exists_mem_forall_notMem_of_forall_not_le`: an ideal that is contained in none of finitely many
  primes has an element outside all of them.
-/

@[expose] public section

/-- Prime avoidance, in element form: an ideal `I` contained in none of the finitely many primes
of a family `s` has an element lying outside every member of `s`. -/
@[sga "3 V 4.1" "more general"]
theorem exists_mem_forall_notMem_of_forall_not_le {R : Type*} [CommRing R]
    {s : Set (Ideal R)} (hs : s.Finite) (hp : ∀ q ∈ s, q.IsPrime) {I : Ideal R}
    (h : ∀ q ∈ s, ¬I ≤ q) : ∃ x ∈ I, ∀ q ∈ s, x ∉ q := by
  by_contra H
  push Not at H
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite hs (f := fun q : Ideal R ↦ q) I I
    fun q hq _ _ ↦ hp q hq).mp fun x hx ↦ by simpa using H x hx
  exact h q hq hle
