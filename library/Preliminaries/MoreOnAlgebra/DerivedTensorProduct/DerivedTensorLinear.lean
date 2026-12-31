/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalar

/-!
# The derived tensor product over a ring is linear in the first variable

For a commutative ring `A`, AxiomMath's canonical derived tensor product
`CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor A` on `D(A)` (Stacks 0BYI) is
`A`-linear in its first variable: for `Y` in `D(A)` the functor `- ⊗ᴸ_A Y` is `A`-linear.

## Main results

* `CochainComplex.DerivedTensor.instLinearFlipObjCanonicalDerivedTensorProductFunctor`: the
  functor `- ⊗ᴸ_A Y` is `A`-linear, by AxiomMath's `DCAG.DerivedTensor.map_smul_id_left`.

## References

* [Stacks, Tag 0BYI]
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace CochainComplex.DerivedTensor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

/-- **The derived tensor product over `A` is `A`-linear in the first variable**, by AxiomMath's
`DCAG.DerivedTensor.map_smul_id_left`. -/
instance instLinearFlipObjCanonicalDerivedTensorProductFunctor
    (Y : DerivedCategory (ModuleCat.{u} A)) :
    ((canonicalDerivedTensorProductFunctor A).flip.obj Y).Linear A where
  map_smul f a := by
    have h : a • f = (a • 𝟙 _) ≫ f := by simp
    rw [h, Functor.map_comp]
    simp [DCAG.DerivedTensor.map_smul_id_left]

end CochainComplex.DerivedTensor
