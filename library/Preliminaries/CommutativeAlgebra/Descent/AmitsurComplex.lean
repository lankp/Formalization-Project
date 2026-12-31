/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Descent/AmitsurComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules

/-!
# The Amitsur complex in degree one

Let `S` be an `R`-algebra and `M` an `R`-module. The *Amitsur complex* is
`0 → M → S ⊗ M → S ⊗ S ⊗ M → ⋯`, whose differentials are the alternating sums of the maps that
insert `1`. This file defines it up to degree two. If `S` is faithfully flat, or if `M` is an
`S`-module, then it is exact in degree one.

## Main definitions

* `Module.Descent.amitsurAug`: the map `M → S ⊗[R] M`, `m ↦ 1 ⊗ m`.
* `Module.Descent.amitsurDiff₀`: the differential `S ⊗[R] M → S ⊗[R] (S ⊗[R] M)`.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open TensorProduct

namespace Module.Descent

variable (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The augmentation `M →ₗ[R] S ⊗[R] M`, `m ↦ 1 ⊗ₜ m`, of the Amitsur complex of `M` along
`R → S`. -/
def amitsurAug : M →ₗ[R] S ⊗[R] M := TensorProduct.mk R S M 1

/-- `Module.Descent.amitsurAug` on an element. -/
@[simp]
lemma amitsurAug_apply (m : M) : amitsurAug R S M m = (1 : S) ⊗ₜ[R] m := rfl

/-- The degree-zero differential of the Amitsur complex of `M` along `R → S`, the difference of
the two maps `S ⊗[R] M → S ⊗[R] (S ⊗[R] M)` inserting a `1`. -/
noncomputable def amitsurDiff₀ : S ⊗[R] M →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  LinearMap.lTensor S (TensorProduct.mk R S M 1) - TensorProduct.mk R S (S ⊗[R] M) 1

/-- `Module.Descent.amitsurDiff₀` on a pure tensor. -/
@[simp]
lemma amitsurDiff₀_tmul (s : S) (m : M) :
    amitsurDiff₀ R S M (s ⊗ₜ[R] m) =
      s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] m) - (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] m) := rfl

/-- Exactness of the Amitsur complex in degree zero, for `S` faithfully flat over `R`: the kernel
of the degree-zero differential is the image of the augmentation. -/
theorem exact_amitsur_degree_zero [Module.FaithfullyFlat R S] :
    Function.Exact (amitsurAug R S M) (amitsurDiff₀ R S M) :=
  exact_mk_one R S M

end Module.Descent
