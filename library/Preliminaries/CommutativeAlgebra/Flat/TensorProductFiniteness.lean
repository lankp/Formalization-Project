/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/TensorProductFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finiteness of a tensor product over a subring

For an `R`-algebra `A`, a finite `A`-module `M` and a finite `R`-module `N`, the module `M ⊗[R] N`
is finite over `A`.
-/

@[expose] public section

universe u v w x

open scoped TensorProduct

namespace Module.Finite

/-- A tensor product `M ⊗[R] N` of a finite `A`-module with a finite `R`-module is finite
over `A`, for `A` an `R`-algebra acting on `M` compatibly with `R`. -/
theorem tensorProduct_right (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] (M : Type w) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite A M] (N : Type x) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite A (M ⊗[R] N) :=
  Module.Finite.equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M N)

end Module.Finite
