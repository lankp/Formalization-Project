/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/WeaklyAssociatedFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Weakly associated primes and extension of the ground field

Let `K / k` be a field extension, `R` a `k`-algebra and `M` an `R`-module. If a prime
`𝔮 ⊂ R ⊗_k K` lying over `𝔭 ⊂ R` is weakly associated to the `R ⊗_k K`-module `M ⊗_k K`, then
`𝔭` is weakly associated to `M`.

The proof reduces the statement in three steps. First, an element `z ∈ M ⊗_k K` whose annihilator
has `𝔮` as a minimal prime already lives in `M ⊗_k E` for an intermediate field `E` which is
finite over `L = k(xᵢ)`, where `(xᵢ)` is a transcendence basis of `K / k`; since
`R ⊗_k E → R ⊗_k K` is flat, `𝔮 ∩ (R ⊗_k E)` is minimal over the annihilator of `z` in the
smaller ring. Second, `R ⊗_k L → R ⊗_k E` is finite, so the contraction of `𝔮` to `R ⊗_k L` is
weakly associated to `M ⊗_k E` viewed as an `R ⊗_k L`-module. Third, since `κ(𝔭) ⊗_k L` is a
domain, every element of `R ⊗_k L` outside that contraction acts on `M ⊗_k E` injectively up to
elements of `R \ 𝔭`, which shows that `𝔭` is weakly associated to `M ⊗_k E`, a direct sum of
copies of `M`.

## Main results

* `IsWeaklyAssociatedPrime.of_tensorProduct_free`: a prime weakly associated to `P ⊗[R] M`,
  with `P` free, is weakly associated to `M`.

## Implementation notes

The `R ⊗_k K`-module `M ⊗_k K` is written as the base change `(R ⊗[k] K) ⊗[R] M`, to which it is
canonically isomorphic; this is the form in which Mathlib equips it with its module structure.
The prime `𝔭` that `𝔮` lies over is `𝔮.comap (algebraMap R (R ⊗[k] K))`.

The argument follows the source, except that the purely transcendental case is not reduced to a
local ring `R`: the Nakayama argument there is replaced by a nonzero `R`-linear map from a finite
submodule of `M` to `κ(𝔭)` (`Module.exists_linearMap_residueField_ne_zero`), and the finite step
does not split `M ⊗_k E` into copies of `M ⊗_k L` but uses flatness of `R ⊗_k E` over
`R ⊗_k L` (`TensorProduct.exists_notMem_smul_eq_zero_of_flat`).

## References

* [Stacks, Tag 0CUB](https://stacks.math.columbia.edu/tag/0CUB)
-/

@[expose] public section

open TensorProduct

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A prime weakly associated to a direct sum `⨁_{i ∈ ι} M` of copies of `M` is weakly
associated to `M`: the annihilator of `(m_i)_i` is the finite intersection of the annihilators
of the nonzero `m_i`, and a prime minimal over a finite intersection is minimal over one of the
ideals intersected. -/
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
    by_contra! H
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
  exact ⟨c i, ⟨hp, hi⟩, fun P hP hPp => hc.2 ⟨hP.1, (hle i).trans hP.2⟩ hPp⟩

/-- A linear equivalence preserves the annihilator of the span of an element. -/
private theorem annihilator_span_singleton_equiv {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N') (z : N) :
    (R ∙ e z).annihilator = (R ∙ z).annihilator := by
  ext r
  simp only [Submodule.mem_annihilator_span_singleton, ← map_smul, e.map_eq_zero_iff]

/-- If `P` is a free `R`-module, a prime weakly associated to `P ⊗[R] M` is weakly associated
to `M`, since `P ⊗[R] M` is a direct sum of copies of `M`. -/
@[ega "IV 3.3.8" "special case"]
theorem IsWeaklyAssociatedPrime.of_tensorProduct_free (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Free R P] {p : Ideal R} (h : IsWeaklyAssociatedPrime R (P ⊗[R] M) p) :
    IsWeaklyAssociatedPrime R M p := by
  obtain ⟨z, hz⟩ := h
  let e := TensorProduct.equivFinsuppOfBasisLeft (M := P) (N := M) (Module.Free.chooseBasis R P)
  refine IsWeaklyAssociatedPrime.of_finsupp (ι := Module.Free.ChooseBasisIndex R P) ⟨e z, ?_⟩
  rwa [annihilator_span_singleton_equiv]

end
