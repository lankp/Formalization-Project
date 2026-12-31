/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/AvoidingPrimes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Simultaneously avoiding finitely many prime ideals

If an ideal is contained in no member of a finite family of prime ideals, then each residue class
modulo that ideal has a representative that lies in none of these primes.

## Main results

* `Ideal.exists_lift_avoiding_primes`: a representative of a residue class avoiding a given
  finite family of prime ideals.

## References

* [Stacks Project, Tag 09NK](https://stacks.math.columbia.edu/tag/09NK)
-/

@[expose] public section

universe u

namespace Ideal

/-- Each member of a finite family of ideals is contained in a maximal member. -/
private lemma exists_maximalFor_le {A ι : Type*} [CommRing A] [Finite ι] (p : ι → Ideal A)
    (i : ι) : ∃ j, MaximalFor (fun _ ↦ True) p j ∧ p i ≤ p j := by
  obtain ⟨_, hij, ⟨j, rfl⟩, hj⟩ := (Set.finite_range p).exists_le_maximal ⟨i, rfl⟩
  exact ⟨j, ⟨trivial, fun l _ hl ↦ hj ⟨l, rfl⟩ hl⟩, hij⟩

/-- Let `p` be a finite family of prime ideals, none of which contains the ideal `I`, and let `f`
be an element of the ring. There is an element of `I` that lies in no maximal member of the family
containing `f`, and in every maximal member not containing `f`. -/
private lemma exists_mem_forall_maximalFor {A ι : Type*} [CommRing A] [Finite ι] (I : Ideal A)
    (p : ι → Ideal A) (hp : ∀ i, (p i).IsPrime) (hI : ∀ i, ¬ I ≤ p i) (f : A) :
    ∃ g ∈ I, ∀ i, MaximalFor (fun _ ↦ True) p i → (g ∈ p i ↔ f ∉ p i) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, I.zero_mem, isEmptyElim⟩
  have := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i ↦ MaximalFor (fun _ ↦ True) p i ∧ f ∈ p i
  let T : Finset ι := Finset.univ.filter fun i ↦ MaximalFor (fun _ ↦ True) p i ∧ f ∉ p i
  have hJ : ∀ i ∈ S, ¬ I * T.prod p ≤ p i := by
    intro i hi hle
    obtain ⟨-, -, hfi⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, hj, hji⟩ :=
      ((hp i).prod_le).mp (((hp i).mul_le.mp hle).resolve_left (hI i))
    obtain ⟨-, hjmax, hfj⟩ := Finset.mem_filter.mp hj
    exact hfj (hjmax.2 trivial hji hfi)
  have hnot : ¬ ((I * T.prod p : Ideal A) : Set A) ⊆ ⋃ i ∈ (S : Set ι), (p i : Set A) := by
    intro hsub
    obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime i₀ i₀ fun i _ _ _ ↦ hp i).mp hsub
    exact hJ i hi hle
  obtain ⟨g, hg, hgS⟩ := Set.not_subset.mp hnot
  refine ⟨g, Ideal.mul_le_left hg, fun i hi ↦ ⟨fun hgi hfi ↦ hgS ?_, fun hfi ↦ ?_⟩⟩
  · exact Set.mem_biUnion (Finset.mem_coe.mpr (by simp [S, hi, hfi])) hgi
  · exact (hp i).prod_le.mpr ⟨i, by simp [T, hi, hfi], le_rfl⟩ (Ideal.mul_le_right hg)

/-- If an ideal `I` is contained in no member of a finite family of prime ideals, then each class
modulo `I` has a representative that lies in none of these primes. -/
@[stacks 09NK]
theorem exists_lift_avoiding_primes
    {A : Type u} [CommRing A] (I : Ideal A) {r : ℕ} (p : Fin r → Ideal A)
    (hp : ∀ i, (p i).IsPrime) (hI : ∀ i, ¬ I ≤ p i) (fbar : A ⧸ I) :
    ∃ f : A, (∀ i, f ∉ p i) ∧ Ideal.Quotient.mk I f = fbar := by
  obtain ⟨f, rfl⟩ := Quotient.mk_surjective fbar
  obtain ⟨g, hgI, hg⟩ := exists_mem_forall_maximalFor I p hp hI f
  refine ⟨f + g, fun i hfi ↦ ?_, by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hgI]⟩
  obtain ⟨j, hj, hij⟩ := exists_maximalFor_le p i
  by_cases hf : f ∈ p j
  · exact (hg j hj).mp ((Submodule.add_mem_iff_right _ hf).mp (hij hfi)) hf
  · exact hf ((Submodule.add_mem_iff_left _ ((hg j hj).mpr hf)).mp (hij hfi))

end Ideal

end
