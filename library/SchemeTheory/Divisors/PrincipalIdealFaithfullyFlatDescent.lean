/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/PrincipalIdealFaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent of membership in a principal ideal along a faithfully flat ring map

Let `R → S` be a faithfully flat ring map and let `a : R`. An element of `R` whose image in `S`
is a multiple of the image of `a` is already a multiple of `a`; consequently the principal ideal
`(a)` is recovered from its extension `(a)S` by contraction, and an ideal of `R` whose extension
to `S` is contained in `(a)S` is contained in `(a)`.

This is the elementwise half of faithfully flat descent for ideals, and it is what the étale
descent of local principality consumes: the defining ideal of a closed subspace on an affine
étale chart becomes a multiple of a single generator only after a further étale covering, and a
covering family of affine charts makes the product of their rings of global functions faithfully
flat over the ring of the chart, so each individual membership descends.

No finiteness of the ideal is needed anywhere: membership descends one element at a time.

## Main results

* `DCAG.Divisors.mem_span_singleton_of_map_mem_span_singleton`: membership in a principal ideal
  descends along a faithfully flat ring map.

## Implementation notes

The descent is `Module.Descent.mem_range_of_one_tmul_mem_range`, which detects membership in the
image of an `R`-linear map by a faithfully flat base change. The principal ideal `(a)` is the
image of multiplication by `a`, `LinearMap.span_singleton_eq_range`, and the hypothesis is
transported to the required membership of `1 ⊗ₜ t` in the image of the base change by the
identification `S ⊗[R] R ≅ S` of `TensorProduct.rid`: it takes `1 ⊗ₜ t` to the image of `t` and
`c ⊗ₜ a` to `c` times the image of `a`, so the two pure tensors agree exactly when the given
factorisation holds in `S`.

## References

* [Stacks Project, Tag 05AY](https://stacks.math.columbia.edu/tag/05AY)
-/

@[expose] public section

open TensorProduct

namespace DCAG.Divisors

/-- **Membership in a principal ideal descends along a faithfully flat ring map.** If the image
of `t` in `S` is a multiple of the image of `a`, then `t` is a multiple of `a` in `R`. -/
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
