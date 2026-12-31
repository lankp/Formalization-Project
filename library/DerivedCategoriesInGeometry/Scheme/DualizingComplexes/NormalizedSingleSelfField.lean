/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/NormalizedSingleSelfField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom

/-!
# A field in degree zero is a normalized dualizing complex

## Main results

* `Dualizing.isNormalizedDualizingComplex_single_self_of_isField`: `A[0]` is a normalized
  dualizing complex over a commutative ring `A` which is a field.

## Implementation notes

The hypothesis is `IsField A`, not a `Field` instance, so that the statement applies to rings of
sections such as `Γ(Spec k, ⊤)`.
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- For a commutative ring `A` which is a field, `A[0]` is a normalized dualizing complex. -/
theorem isNormalizedDualizingComplex_single_self_of_isField {A : Type u} [CommRing A]
    (hA : IsField A) [IsNoetherianRing A] [IsLocalRing A] :
    IsNormalizedDualizingComplex.{u, u}
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  let := hA.toField
  refine isNormalizedDualizingComplex_of_homology_bounds _
    (IsRegularLocalRing.isGorensteinLocalRing A)
    0 (by rw [ringKrullDim_eq_zero_of_isField hA]; rfl) (fun i hi ↦ ?_) ?_
  · exact DerivedCategory.isZero_of_isGE _ 0 i (by simpa using hi)
  · have e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
      (ModuleCat.of A A)
    rw [Nat.cast_zero, neg_zero]
    exact e.toLinearEquiv.toEquiv.nontrivial_congr.mpr (inferInstanceAs (Nontrivial A))

end Dualizing

end
