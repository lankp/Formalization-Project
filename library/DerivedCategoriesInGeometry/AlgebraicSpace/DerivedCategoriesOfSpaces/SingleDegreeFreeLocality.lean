/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SingleDegreeFreeLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.ModulesOnSites.Sheaf.ZeroLocality
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Being a locally free module placed in one degree is étale local

Let `Y` be an algebraic space and `K` an object of `D(𝒪_Y)`. Then `K` is a finite locally free
module of rank `r` placed in degree `i` if and only if every point of `Y` lies in the image of an
étale chart `V` such that the derived restriction of `K` to `V` is `𝒪_V^{⊕r}[-i]`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSingleIsoOfIsEtale`: for `f` étale,
  `Lf^*(M[-i]) = (f^*M)[-i]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For `f` étale, the derived pullback of a module placed in degree `i` is its pullback placed
in degree `i`. -/
def smallEtaleDerivedModulePullbackSingleIsoOfIsEtale {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom)
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (i : ℤ) :
    (smallEtaleDerivedModulePullback B S hS f).obj
        ((DerivedCategory.singleFunctor _ i).obj M) ≅
      (DerivedCategory.singleFunctor _ i).obj ((modulePullback B S hS f).obj M) :=
  have := modulePullback_additive f
  (smallEtaleDerivedModulePullback B S hS f).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ i).app M) ≪≫
    smallEtaleDerivedModulePullbackObjQIsoOfIsEtale f hf _ ≪≫
    (DerivedCategory.Q).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (modulePullback B S hS f)
        (ComplexShape.up ℤ) i).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ i).app _).symm

end AlgebraicGeometry.Space

end
