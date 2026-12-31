/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDuality/BaseChangeIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Dualizing.BaseChangeComparison.TensorComparisonResolved
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse

/-!
# Base change of the right adjoint of restriction of scalars for a perfect algebra

Let `A` and `R'` be Tor independent algebras over `R` and `A' = A ⊗_R R'`. If `A` is perfect as an
`R`-module, then the base change morphism `RHom_R(A, K) ⊗ᴸ_A A' ⟶ RHom_{R'}(A', K ⊗ᴸ_R R')` is an
isomorphism for every `K` in `D(R)`.

## Main results

* `Dualizing.isIso_derivedHomBaseChange_of_isPerfect`

## Implementation notes

The derived extensions of scalars along `R → R'` and `A → A'` are arguments, given with their
universal property.

## References

* [Stacks Project, Tag 0BZP](https://stacks.math.columbia.edu/tag/0BZP)
* [Stacks Project, Tag 0E29](https://stacks.math.columbia.edu/tag/0E29)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped ChangeOfRings

universe uR uA uRp v w

namespace Dualizing

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

/-- If `A` is perfect as an `R`-module, then so is `A` in degree zero as an object of `D(R)` in a
larger universe. -/
theorem isPerfect_singleULiftAlgebra {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]
    [Algebra R A] (hA : DCAG.Perfect.IsPerfectModule (R := R) A) :
    DCAG.Perfect.IsPerfect
      ((DerivedCategory.singleFunctor (ModuleCat.{max w uR uA} R) 0).obj
        ((ModuleCat.restrictScalars (algebraMap R A)).obj
          (ModuleCat.of A (ULift.{max w uR uA, uA} A)))) := by
  have h : DCAG.Perfect.IsPerfectModule (R := R) (ULift.{max w uR uA, uA} A) :=
    DCAG.Perfect.isPerfectModule_ulift A hA
  exact DCAG.Perfect.isPerfect_of_iso
    ((DerivedCategory.singleFunctor (ModuleCat.{max w uR uA} R) 0).mapIso
      uliftAlgebraRestrictScalarsIso.{uR, uA, w}).symm h

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (hTor : RingTheory.TorIndependence.TorIndependent R A R')
  (baseChangeR :
    DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (comparisonR :
    DerivedCategory.Q ⋙ baseChangeR ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerivedR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ)))
  (baseChangeA :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (comparisonA :
    DerivedCategory.Q ⋙ baseChangeA ⟶
      (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerivedA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ)))

/-- Let `A` and `R'` be Tor independent algebras over `R`. If `A` is perfect as an `R`-module, then
the base change morphism `RHom_R(A, K) ⊗ᴸ_A (A ⊗_R R') ⟶ RHom_{R'}(A ⊗_R R', K ⊗ᴸ_R R')`
([Stacks, Tag 0E29]) is an isomorphism of functors. -/
@[stacks 0BZP]
theorem isIso_derivedHomBaseChange_of_isPerfect
    (hA : DCAG.Perfect.IsPerfectModule (R := R) A) :
    IsIso (derivedHomBaseChange.{uR, uA, uRp, v} hTor baseChangeR comparisonR isLeftDerivedR
      baseChangeA comparisonA isLeftDerivedA) := by
  have := isLeftDerivedR
  have := isLeftDerivedA
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  obtain ⟨sourceIso, targetIso, h⟩ :=
    exists_restrictScalars_map_derivedHomBaseChange_app_eq hTor baseChangeR comparisonR
      baseChangeA comparisonA K
  exact isIso_derivedHomBaseChange_app_of_isPerfect_of_comparison hTor baseChangeR comparisonR
    isLeftDerivedR baseChangeA comparisonA isLeftDerivedA
    (isPerfect_singleULiftAlgebra.{uR, uA, max v uRp} hA) K sourceIso targetIso h

end Dualizing

end
