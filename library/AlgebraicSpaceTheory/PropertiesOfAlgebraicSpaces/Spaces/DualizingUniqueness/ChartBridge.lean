/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualizingUniqueness/ChartBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Sites.GlobalSections.ModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DualizingUniqueness.Model
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleOfLocalShift
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# Restriction to a slice of the equi-universe model is restriction to an étale chart
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

/-- Restriction to an étale chart is restriction to the slice at the chart, up to the equivalence
`AlgebraicGeometry.Space.chartModuleSliceEquiv` of the modules on the slice and on the chart. -/
def chartPullbackSliceIso (c : SmallEtale B S hS X.1) :
    etaleModulePullback B S hS (chartToSpace B S hS X c) (isEtale_chartToSpace B S hS X c) ≅
      SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X) c ⋙
        (chartModuleSliceEquiv B S hS X c).functor :=
  (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X c)
    (isEtale_chartToSpace B S hS X c)).symm ≪≫ chartModuleRestrictionSliceIso B S hS X c

/-- The slice of the equi-universe model at `V` and the slice of the small étale site at the image
of `V` carry equivalent categories of modules. -/
def modelSliceModulesEquiv (V : (smallEtaleModelRingedSite B S hS X.1 X.2).C) :
    SheafOfModules.{u} ((structureRingSheaf B S hS X).over
        ((smallEtaleModelEquivalence B S hS X.1).functor.obj V)) ≌
      SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleModelRingedSite B S hS X.1 X.2).O).over V) :=
  DCAG.SheafOfModules.InternalHom.siteEquivModulesOverOfIso
    (J := smallEtaleModelTopology B S hS X.1) (K := SmallEtale.topology B S hS X.1)
    (smallEtaleModelEquivalence B S hS X.1 :
      (smallEtaleModelRingedSite B S hS X.1 X.2).C ≌ SmallEtale B S hS X.1)
    (S := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O)
    (R := structureRingSheaf B S hS X) (𝟙 _) (hφ := IsIso.id _) V

/-- Transport to the model followed by restriction to the slice at `V` is restriction to the slice
at the image of `V` followed by the slice comparison. Both are reindexing of sections along the same
functor `Over V ⥤ SmallEtale X`. -/
def modelRestrictionIso (V : (smallEtaleModelRingedSite B S hS X.1 X.2).C) :
    (modulesEquivModelModules B S hS X.1 X.2).functor ⋙
        SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleModelRingedSite B S hS X.1 X.2).O) V ≅
      SheafOfModules.overFunctor.{u} (structureRingSheaf B S hS X)
          ((smallEtaleModelEquivalence B S hS X.1).functor.obj V) ⋙
        (modelSliceModulesEquiv B S hS X V).functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

end AlgebraicGeometry.Space
