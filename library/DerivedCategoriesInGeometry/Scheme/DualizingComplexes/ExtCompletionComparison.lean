/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/ExtCompletionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison

/-!
# `Ext` as the cohomology of derived Hom

## Main definitions

* `Dualizing.extDerivedHomLinearEquiv`: `Ext^i_A(K, ω) ≃ₗ[A] H^i(RHom_A(K, ω))` for objects `K` and
  `ω` of `D(A)`.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable (A : Type u) [CommRing A]

/-- **`Ext` is the cohomology of derived Hom**: `Ext^i_A(K, ω) ≃ₗ[A] H^i(RHom_A(K, ω))`, for all
objects `K` and `ω` of the derived category. -/
def extDerivedHomLinearEquiv (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ)
    (K : DerivedCategory (ModuleCat.{max u v} A)) :
    (K ⟶ (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((dualizingDerivedHomFunctor.{u, v} A ω).obj (.op K))) :=
  ((DCAG.DerivedHom.ExtComparison.extCohomologyComparisonIso.{u, v} A ω i).app
    (.op K)).toLinearEquiv.trans ULift.moduleEquiv

end Dualizing
