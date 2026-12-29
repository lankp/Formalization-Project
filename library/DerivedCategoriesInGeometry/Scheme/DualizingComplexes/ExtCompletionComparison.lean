/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/ExtCompletionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison

/-!
# `Ext` into a dualizing complex is the completion of a finite module

Let `A` be a commutative ring and `ω` an object of `D(A)`. The comparison
`DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso` identifies the functor
`Hom_{D(A)}(-, ω⟦i⟧)` with the universe-lifted degree-`i` cohomology of `RHom_A(-, ω)` on the
whole derived category. Reading that comparison at a single object and deleting the lift gives
an `A`-linear equivalence

`Ext^i_A(K, ω) ≃ₗ[A] H^i(RHom_A(K, ω))`

for an arbitrary `K` in `D(A)`. The library already had this for `K` a module placed in degree
zero (`Dualizing.extIntoOmegaAtLinearEquiv`); the point here is that no hypothesis on `K` is
needed, and that the right-hand side lives in the module universe of the derived category while
`Ext` does not.

Two consequences are recorded. When `A` is Noetherian, `ω` is dualizing and every cohomology
module of `K` is finite, `Ext^i_A(K, ω)` is a finite `A`-module — the degreewise form of
[Stacks, Tag 0A7C]. And the `I`-adic completion of `Ext^i_A(K, ω)` is the `I`-adic completion of
that finite module, which is what makes the left-hand side of local duality
([Stacks, Tag 0AAK]) the completion of something finite.

## Main results

* `Dualizing.extDerivedHomLinearEquiv` — `Ext^i_A(K, ω) ≃ₗ[A] H^i(RHom_A(K, ω))` for arbitrary
  `K`.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable (A : Type u) [CommRing A]

/-- **`Ext` into a fixed object is the cohomology of derived Hom**, at an arbitrary object of the
derived category. This is the component of
`DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso` at `K`, with the universe lift
removed; `Dualizing.extIntoOmegaAtLinearEquiv` is the special case of a module in degree zero.
No hypothesis on `ω` is needed. -/
public def extDerivedHomLinearEquiv (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ)
    (K : DerivedCategory (ModuleCat.{max u v} A)) :
    (K ⟶ (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((dualizingDerivedHomFunctor.{u, v} A ω).obj (.op K))) :=
  ((DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso.{u, v} A ω i).app
    (.op K)).toLinearEquiv.trans ULift.moduleEquiv

end Dualizing

end
