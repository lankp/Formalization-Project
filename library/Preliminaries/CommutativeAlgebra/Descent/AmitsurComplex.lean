/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Descent/AmitsurComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules

/-!
# Degree-one exactness of the Amitsur complex

Let `R → S` be a ring map and let `M` be an `R`-module. The *Amitsur complex* (or descent complex,
or Čech complex) of `M` along `R → S` is

`0 → M → S ⊗[R] M → S ⊗[R] S ⊗[R] M → S ⊗[R] S ⊗[R] S ⊗[R] M → ⋯`,

where the differential in degree `n` is the alternating sum of the `n + 2` maps inserting a `1`
into one of the `S`-slots. This file constructs the complex up to degree two and proves that for
`S` faithfully flat over `R` it is exact in degree one: every `1`-cocycle is a coboundary.

The proof is by an explicit contracting homotopy. After base changing to `S` the complex becomes
split: the map multiplying together the two leading tensor factors is a homotopy between the
identity and zero, with no flatness hypothesis whatsoever. Faithful flatness enters only through
`Module.FaithfullyFlat.lTensor_reflects_exact`, which transports the resulting exactness back down
to `R`. The same homotopy argument, with the leading tensor factor absorbed into the coefficient
module instead, shows that the complex of an `S`-module is split exact over any base.

Exactness in degree zero is `Module.Descent.exact_mk_one`, restated here as
`Module.Descent.exact_amitsur_degree_zero` so that both degrees are available in the same
notation.

## Main definitions

* `Module.Descent.amitsurAug`: the augmentation `M →ₗ[R] S ⊗[R] M`, `m ↦ 1 ⊗ₜ m`.
* `Module.Descent.amitsurDiff₀`: the differential `S ⊗[R] M →ₗ[R] S ⊗[R] (S ⊗[R] M)` from degree
  zero to degree one.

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
