/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleLeftTensorHomDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomTransport
public import Preliminaries.Categories.Adjunction.LeftTensorHomDiagonalTransport
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.MoreOnAlgebra.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The map `P ⊗^L RHom(M, K) ⟶ RHom(M, P ⊗^L K)` on an algebraic space and on its small model

The equivalence of the derived categories of an algebraic space and of the small model of its étale
site is compatible with the associators of the derived tensor products. So it is compatible with the
maps `P ⊗^L RHom(M, K) ⟶ RHom(M, P ⊗^L K)`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleModelDerivedTensorIso_associativity`: the compatibility with
  the associators.
* `AlgebraicGeometry.Space.isIso_leftTensorHomDiagonal_of_model`: the map on the algebraic space is
  an isomorphism if that on the model is.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0BYU](https://stacks.math.columbia.edu/tag/0BYU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

/-- The equivalence of derived categories with the model is compatible with the associators of
`⊗^L`. -/
theorem smallEtaleModelDerivedTensorIso_associativity (X : AlgebraicSpaces B S hS)
    (A A' A'' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleModelDerivedEquivalence B S hS X).functor.map
          (smallEtaleDerivedTensorAssociator X A A' A'').hom ≫
        (smallEtaleModelDerivedTensorIso B S hS X).hom.app
          (A, ((smallEtaleDerivedTensor B S hS X).obj A').obj A'') ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor
          (smallEtaleModelRingedSite B S hS X.1 X.2)).obj
            ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj A)).map
          ((smallEtaleModelDerivedTensorIso B S hS X).hom.app (A', A'')) =
      (smallEtaleModelDerivedTensorIso B S hS X).hom.app
          (((smallEtaleDerivedTensor B S hS X).obj A).obj A', A'') ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor
          (smallEtaleModelRingedSite B S hS X.1 X.2)).map
            ((smallEtaleModelDerivedTensorIso B S hS X).hom.app (A, A'))).app
          ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj A'') ≫
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct
          (smallEtaleModelRingedSite B S hS X.1 X.2)).associatorGeneral
            ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj A)
            ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj A')
            ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj A'')).hom :=
  CategoryTheory.PullbackInternalHom.assoc_of_natIso (smallEtaleDerivedTensorAssociator X)
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS X.1 X.2)).associatorGeneral
    (smallEtaleModelDerivedPullbackIso B S hS X)
    (DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso
      (smallEtaleModelRingedToposHom B S hS X)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS X.1 X.2))
      (smallEtaleDerivedTensorProduct B S hS X))
    (smallEtaleModelDerivedTensorIso B S hS X)
    (fun A A' => by simp [smallEtaleModelDerivedTensorIso])
    (fun a b e => (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS X.1 X.2)).associatorGeneral_naturality a b e)
    A A' A''
    (DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_associativity
      (smallEtaleModelRingedToposHom B S hS X)
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS X.1 X.2))
      (smallEtaleDerivedTensorProduct B S hS X) A A' A'')

/-- The map `P ⊗^L RHom(M, K) ⟶ RHom(M, P ⊗^L K)` on an algebraic space is an isomorphism if the
corresponding map on the model is. -/
theorem isIso_leftTensorHomDiagonal_of_model (X : AlgebraicSpaces B S hS)
    (P M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (h : IsIso (CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
      (DCAG.SheafOfModules.derivedTensorProductFunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
      (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
      (RingedSite.derivedTensorSheafHomAdjunction (smallEtaleModelRingedSite B S hS X.1 X.2))
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS X.1 X.2)).associatorGeneral
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj P)
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj M)
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj K))) :
    IsIso (CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
      (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedSheafHom B S hS X)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X) (smallEtaleDerivedTensorAssociator X)
      P M K) :=
  CategoryTheory.PullbackInternalHom.isIso_leftTensorHomDiagonal_transport
    (smallEtaleModelDerivedEquivalence B S hS X) (smallEtaleDerivedTensor B S hS X)
    (DCAG.SheafOfModules.derivedTensorProductFunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
    (smallEtaleModelDerivedTensorIso B S hS X)
    (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
    (RingedSite.derivedTensorSheafHomAdjunction (smallEtaleModelRingedSite B S hS X.1 X.2))
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
    (smallEtaleDerivedTensorRightIso B S hS X) (smallEtaleDerivedTensorRightIso_hom_app X)
    (smallEtaleDerivedTensorSheafHomAdjunction_eq X)
    (smallEtaleDerivedTensorAssociator X)
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS X.1 X.2)).associatorGeneral
    (smallEtaleModelDerivedTensorIso_associativity X)
    (fun A _ _ b E => (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS X.1 X.2)).associatorGeneral_naturality_middle A b E)
    P M K h

end AlgebraicGeometry.Space

end
