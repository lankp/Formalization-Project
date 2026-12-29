/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/Separable/TFAE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.FieldTheory.SeparablyGenerated

public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct

/-!
# Separable field extensions

## Main results

* `Algebra.isSeparableExtension_tfae`: for a field `k` of exponential characteristic `p`, an
  extension `K/k` is separable if and only if `x ↦ x^p` preserves linear independence over `k`, if
  and only if `K ⊗[k] k^{1/p}` is reduced, if and only if `K` is geometrically reduced over `k`.

## References

* [Stacks Project, Tag 030O](https://stacks.math.columbia.edu/tag/030O)
* [Stacks Project, Tag 030W](https://stacks.math.columbia.edu/tag/030W)
-/

@[expose] public section

namespace DCAG.Separable.PthPowerCriteria

open scoped TensorProduct

/-- Reducedness of a tensor product of algebras does not depend on the order of the factors. -/
private theorem isReduced_tensorProduct_comm {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (h : IsReduced (A ⊗[R] B)) : IsReduced (B ⊗[R] A) :=
  have := h
  isReduced_of_injective (Algebra.TensorProduct.comm R B A)
    (Algebra.TensorProduct.comm R B A).injective

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- If `K` is geometrically reduced over `k` then `K ⊗[k] k^{1/p}` is reduced: the extension
`k^{1/p}/k` is purely inseparable, in particular algebraic. -/
private theorem isReduced_tensorProduct_adjoinPthRoots (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.IsGeometricallyReduced k K] :
    IsReduced (K ⊗[k] AdjoinPthRoots k) :=
  isReduced_tensorProduct_comm inferInstance

open DCAG.FormallySmooth.SeparableTFAE in
/-- **Stacks 030W.** Let `k` be a field of exponential characteristic `p` and let `K/k` be a field
extension. The following are equivalent: `K` is separable over `k` (Definition
[Stacks 030O](https://stacks.math.columbia.edu/tag/030O)); for every `k`-linearly independent
subset `s` of `K` the set of `p`-th powers of elements of `s` is `k`-linearly independent; the ring
`K ⊗_k k^{1/p}` is reduced; and `K` is geometrically reduced over `k`. -/
@[stacks 030W "Stated for the exponential characteristic, so that characteristic zero is the case
  `p = 1`, where all four conditions hold; the source assumes `p > 0`. Condition (2) quantifies over
  arbitrary, not just finite, linearly independent subsets."]
public theorem _root_.Algebra.isSeparableExtension_tfae (k K : Type*) [Field k] [Field K]
    [Algebra k K] (p : ℕ) [ExpChar k p] :
    List.TFAE
      [Algebra.IsSeparableExtension k K,
        ∀ s : Set K, LinearIndepOn k _root_.id s → LinearIndepOn k (· ^ p) s,
        IsReduced (K ⊗[k] AdjoinPthRoots k),
        Algebra.IsGeometricallyReduced k K] := by
  tfae_have 1 → 4 := fun _ ↦ isGeometricallyReduced_of_isSeparableExtension k K
  tfae_have 4 → 3 := fun _ ↦ isReduced_tensorProduct_adjoinPthRoots k K
  tfae_have 3 → 2 := fun h _ hs ↦ linearIndepOn_pow_of_isReduced p h hs
  tfae_have 2 → 1 := fun H ↦ isSeparableExtension_of_forall_linearIndepOn_pow p H
  tfae_finish

end DCAG.Separable.PthPowerCriteria

@[expose] public section

open scoped TensorProduct

end
