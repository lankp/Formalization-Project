/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModulePullbackToSmallZariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackToposGeneral
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.MorphismOfSites.TopologicalComparison
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSiteHomGeneral
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf

/-!
# The morphism of small Zariski sites of a morphism of schemes

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.zariskiRingedSiteHom`: the morphism of ringed sites
  `(X_Zar, 𝒪_X) ⟶ (Y_Zar, 𝒪_Y)` given by a morphism of schemes `X ⟶ Y`, on the sites of opens.

## References

* [Stacks Project, Tag 00X2](https://stacks.math.columbia.edu/tag/00X2)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism of ringed sites `(X_Zar, 𝒪_X) ⟶ (Y_Zar, 𝒪_Y)` given by a morphism of schemes
`f : X ⟶ Y`: the functor `V ↦ f⁻¹(V)` on opens and the homomorphism `𝒪_Y ⟶ f_*𝒪_X`. -/
def Scheme.Hom.zariskiRingedSiteHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RingedSite.HomGeneral X.zariskiRingedSite Y.zariskiRingedSite where
  u := Opens.map f.base
  isMorphismOfSites := (DCAG.ZariskiSite.isMorphismOfSites_opensMap f.base).toIsMorphismOfSites
  fsharp := ObjectProperty.homMk f.c

/-- The functor of `f.zariskiRingedSiteHom` is the preimage of opens. -/
@[simp]
theorem Scheme.Hom.zariskiRingedSiteHom_u {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.zariskiRingedSiteHom.u = Opens.map f.base := rfl

end AlgebraicGeometry

end
