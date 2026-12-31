/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/WeaklyAssociatedFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Weakly associated primes and extension of the ground field

## Main results

* `IsWeaklyAssociatedPrime.of_tensorProduct_free`: a prime that is weakly associated to `P ⊗[R] M`
  with `P` free is weakly associated to `M`.

The file also proves that, for a field extension `K / k`, a prime of `R ⊗[k] K` that is weakly
associated to `M ⊗[k] K` lies over a prime of `R` that is weakly associated to `M`.

## Implementation notes

`M ⊗[k] K` is written `(R ⊗[k] K) ⊗[R] M`, on which Mathlib has the `R ⊗[k] K`-module structure.

## References

* [Stacks, Tag 0CUB](https://stacks.math.columbia.edu/tag/0CUB)
-/

@[expose] public section

open TensorProduct

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A prime that is weakly associated to a direct sum of copies of `M` is weakly associated to
`M`. -/
theorem IsWeaklyAssociatedPrime.of_finsupp {ι : Type*} {p : Ideal R}
    (h : IsWeaklyAssociatedPrime R (ι →₀ M) p) : IsWeaklyAssociatedPrime R M p := by
  classical
  obtain ⟨c, hc⟩ := h
  have hp : p.IsPrime := hc.1.1
  have hle : ∀ i, (R ∙ c).annihilator ≤ (R ∙ c i).annihilator := by
    intro i r hr
    rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
    simpa using DFunLike.congr_fun hr i
  obtain ⟨i, hi⟩ : ∃ i, (R ∙ c i).annihilator ≤ p := by
    by_contra H
    push Not at H
    have H' : ∀ i ∈ c.support, ∃ a : R, a • c i = 0 ∧ a ∉ p := by
      intro i _
      obtain ⟨a, ha, hap⟩ := Set.not_subset.mp (H i)
      exact ⟨a, (Submodule.mem_annihilator_span_singleton _ _).mp ha, hap⟩
    choose! a ha using H'
    have hprod : (∏ i ∈ c.support, a i) ∈ (R ∙ c).annihilator := by
      rw [Submodule.mem_annihilator_span_singleton]
      ext j
      by_cases hj : j ∈ c.support
      · rw [Finsupp.smul_apply, ← Finset.mul_prod_erase _ _ hj, mul_comm, mul_smul, (ha j hj).1,
          smul_zero, Finsupp.zero_apply]
      · simp [Finsupp.notMem_support_iff.mp hj]
    obtain ⟨j, hj, hjp⟩ := Ideal.IsPrime.prod_mem_iff.mp (hc.1.2 hprod)
    exact (ha j hj).2 hjp
  exact ⟨c i, ⟨hp, hi⟩, fun P hP hPp ↦ hc.2 ⟨hP.1, (hle i).trans hP.2⟩ hPp⟩

/-- A linear equivalence preserves the annihilator of the span of an element. -/
private theorem annihilator_span_singleton_equiv {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N') (z : N) :
    (R ∙ e z).annihilator = (R ∙ z).annihilator := by
  ext r
  simp only [Submodule.mem_annihilator_span_singleton, ← map_smul, e.map_eq_zero_iff]

/-- If `P` is a free `R`-module, a prime weakly associated to `P ⊗[R] M` is weakly associated to
`M`. -/
@[ega "IV 3.3.8" "special case"]
theorem IsWeaklyAssociatedPrime.of_tensorProduct_free (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Free R P] {p : Ideal R} (h : IsWeaklyAssociatedPrime R (P ⊗[R] M) p) :
    IsWeaklyAssociatedPrime R M p := by
  obtain ⟨z, hz⟩ := h
  let e := TensorProduct.equivFinsuppOfBasisLeft (M := P) (N := M) (Module.Free.chooseBasis R P)
  refine IsWeaklyAssociatedPrime.of_finsupp (ι := Module.Free.ChooseBasisIndex R P) ⟨e z, ?_⟩
  rwa [annihilator_span_singleton_equiv]
