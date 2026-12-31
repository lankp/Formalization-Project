/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FlatStalkFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent

/-!
# Descent of finiteness along a flat local homomorphism

Let `R → T` be a flat local homomorphism of local rings and let `M` be an `R`-module.

## Main results

* `Module.FinitePresentation.of_isBaseChange_of_flat_of_isLocalHom`,
  `Module.FinitePresentation.of_tensorProduct_of_flat_of_isLocalHom`: if the base change of `M` to
  `T` is of finite presentation, then so is `M`.
* `Module.Finite.of_isBaseChange_of_flat_of_isLocalHom`,
  `Module.Finite.of_tensorProduct_of_flat_of_isLocalHom`: the same for finite modules.

## References

* [Stacks Project, Tag 05I7](https://stacks.math.columbia.edu/tag/05I7)
* [Stacks Project, Tag 03C4](https://stacks.math.columbia.edu/tag/03C4)
* [Stacks Project, Tag 00HR](https://stacks.math.columbia.edu/tag/00HR)
-/

@[expose] public section

open scoped TensorProduct

universe u v w t

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] {T : Type v} [CommRing T] [IsLocalRing T]
  [Algebra R T] [Module.Flat R T] [IsLocalHom (algebraMap R T)]
  {M : Type w} [AddCommGroup M] [Module R M]

/-- Let `R → T` be a flat local homomorphism of local rings. An `R`-module whose base change to `T`
is of finite presentation is of finite presentation. -/
theorem FinitePresentation.of_isBaseChange_of_flat_of_isLocalHom {N : Type t}
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N] (f : M →ₗ[R] N)
    (h : IsBaseChange T f) [Module.FinitePresentation T N] : Module.FinitePresentation R M :=
  have : Module.FaithfullyFlat R T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  Module.FinitePresentation.of_isBaseChange_of_faithfullyFlat f h

/-- Finite presentation descends along a flat local homomorphism, for the base change written as a
tensor product. -/
theorem FinitePresentation.of_tensorProduct_of_flat_of_isLocalHom
    [Module.FinitePresentation T (T ⊗[R] M)] : Module.FinitePresentation R M :=
  FinitePresentation.of_isBaseChange_of_flat_of_isLocalHom
    (TensorProduct.mk R T M 1) (TensorProduct.isBaseChange R M T)

end Module
