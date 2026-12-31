/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartwiseBaseChangeTensorRight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineBaseChangeCompCriterion
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorCoherence
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout

/-!
# The derived pullback and the braiding of the derived tensor product

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`: the isomorphism
  `Lg^*(A ⊗ A') ≅ Lg^* A ⊗ Lg^* A'` is compatible with the braidings.

## References

* [Stacks Project, Tag 0DKG](https://stacks.math.columbia.edu/tag/0DKG)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `g : X' ⟶ X` be a morphism of algebraic spaces. The isomorphism `Lg^*(A ⊗ A') ≅ Lg^* A ⊗
Lg^* A'` is compatible with the braidings of the derived tensor products. -/
theorem smallEtaleDerivedPullbackTensorIso_braiding {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (A A' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedModulePullback B S hS g).map
          ((smallEtaleDerivedTensorProduct B S hS X).braiding A A').hom ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (A', A) =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (A, A') ≫
        ((smallEtaleDerivedTensorProduct B S hS X').braiding
          ((smallEtaleDerivedModulePullback B S hS g).obj A)
          ((smallEtaleDerivedModulePullback B S hS g).obj A')).hom :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_braiding
    (smallEtaleRingedToposHom B S hS g) (smallEtaleDerivedTensorProduct B S hS X')
    (smallEtaleDerivedTensorProduct B S hS X) A A'

end AlgebraicGeometry.Space

end
