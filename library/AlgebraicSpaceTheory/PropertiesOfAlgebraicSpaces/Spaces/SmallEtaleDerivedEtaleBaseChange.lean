/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompUnit
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.Categories.Adjunction.UnitSectionProjection
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Étale base change for the derived direct image on algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isEtale`: for a cartesian square
  of algebraic spaces with $g$ étale and representable, the base change map $Lg^* Rf_* K \to Rf'_*
  L(g')^* K$ is an isomorphism.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

public section

open CategoryTheory
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- For a cartesian square of algebraic spaces with $g$ étale and representable, the base change map
$Lg^* Rf_* K \to Rf'_* L(g')^* K$ is an isomorphism for every $K$ in $D(\mathcal O_X)$. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_isEtale (sq : IsPullback g' f' f g)
    (hg : IsEtale B S hS g.hom) (_hrep : yoneda.relativelyRepresentable g.hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w K) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_isIso_underived B S hS f g f' g' sq.w hg
    (isEtale_of_isPullback B S hS f' g' g f sq.flip hg)
    (isIso_smallEtaleUnderivedBaseChangeMap_of_isIso B S hS f g f' g' sq.w
      (isIso_smallEtaleModuleBaseChangeMap_of_isIso_moduleBaseChangeMap B S hS f g f' g' sq.w
        (isIso_moduleBaseChangeMap_of_isEtale B S hS g' f' f g sq hg))) K

end AlgebraicGeometry.Space
