/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackUnitComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PullbackStructureSheafComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChangeEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpaceMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackCompAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Preliminaries.Categories.Adjunction.BaseChangeSquareTransport
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnitComp
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherenceOnAChaoticSite
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyFactorsh
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewisePathComparison
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtendScalarsAlongSurjection
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.ModulesOnSites.ExtendScalarsCentral
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The derived pullback of the structure sheaf along a composite of algebraic spaces

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of algebraic spaces, the identifications
`Lφ^*(𝒪[0]) ≅ 𝒪[0]` (`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso`) are
compatible with the composition law `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso`): the two identifications of
`Lf^* Lg^* 𝒪_Z[0]` with `𝒪_X[0]` agree.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Z : AlgebraicSpaces B S hS}

/-- The identifications `L(-)^*(𝒪[0]) ≅ 𝒪[0]` are compatible with composition: for `f : X ⟶ Y` and
`g : Y ⟶ Z`, the composition law `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D at `𝒪_Z[0]`, followed by
`L(f ≫ g)^*(𝒪_Z[0]) ≅ 𝒪_X[0]`, is `Lf^*` of `Lg^*(𝒪_Z[0]) ≅ 𝒪_Y[0]` followed by
`Lf^*(𝒪_Y[0]) ≅ 𝒪_X[0]`. -/
theorem smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z))) ≫
      (smallEtaleDerivedModulePullbackUnitIso (f ≫ g)).hom =
    (smallEtaleDerivedModulePullback B S hS f).map (smallEtaleDerivedModulePullbackUnitIso g).hom ≫
      (smallEtaleDerivedModulePullbackUnitIso f).hom := by
  have key :=
    DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackCompIso_hom_app_unit_comp
      (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g)
      (smallEtaleRingedToposHom B S hS (f ≫ g)) (pullbackModulesCompTransport B S hS f g)
  have he := RingedToposHom.pullbackModulesObjUnitIso_hom_comp_of_eq
    (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g)
    (smallEtaleRingedToposHom B S hS (f ≫ g)) (pushforwardModulesCompAt B S hS f g)
    (smallToposMorphismTypeUComp B S hS f g).hom
    (fun N ↦ moduleSheafFunctor_map_pushforwardModulesCompAt_hom_app B S hS f g N)
    ((RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).symm ≪≫ pullbackModulesCompTransport B S hS f g)
    (smallEtaleModulePullbackCompIso_eq_leftAdjointCompIso B S hS f g)
  exact (Category.assoc _ _ _).trans (key he)

end AlgebraicGeometry.Space
