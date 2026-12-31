/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/PrincipalIdealFaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent

/-!
# Principal ideals and faithfully flat ring maps

Let `S` be a faithfully flat algebra over a ring `R`. An element of `R` is a multiple of `a` if its
image in `S` is a multiple of the image of `a`.

## Main results

* `DCAG.Divisors.mem_span_singleton_of_map_mem_span_singleton`

## References

* [Stacks Project, Tag 05AY](https://stacks.math.columbia.edu/tag/05AY)
-/

@[expose] public section

open TensorProduct

namespace DCAG.Divisors

/-- Let `S` be a faithfully flat algebra over `R`. If the image of `t` in `S` is a multiple of the
image of `a`, then `t` is a multiple of `a`. -/
theorem mem_span_singleton_of_map_mem_span_singleton
    {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {a t : R}
    (h : algebraMap R S t ∈ Ideal.span ({algebraMap R S a} : Set S)) :
    t ∈ Ideal.span ({a} : Set R) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hrange : Ideal.span ({a} : Set R) = LinearMap.range (LinearMap.toSpanSingleton R R a) := by
    rw [← LinearMap.span_singleton_eq_range]
  rw [hrange]
  refine Module.Descent.mem_range_of_one_tmul_mem_range R S _ ⟨c ⊗ₜ[R] (1 : R), ?_⟩
  have h1 : (LinearMap.lTensor S (LinearMap.toSpanSingleton R R a)) (c ⊗ₜ[R] (1 : R))
      = c ⊗ₜ[R] a := by
    rw [LinearMap.lTensor_tmul]
    congr 1
    simp
  rw [h1]
  refine (TensorProduct.rid R S).injective ?_
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, Algebra.smul_def, Algebra.smul_def,
    mul_one, ← hc]
  ring

end DCAG.Divisors

end
