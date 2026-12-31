/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/ZariskiRingedToposHomModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSiteHomGeneral
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.AssociatedModulePullbackToSmallZariski
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.MoreOnMorphisms.SchemeCotangentComplex
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf

/-!
# Modules along a morphism of schemes and of Zariski ringed topoi

A morphism of schemes `f : X ⟶ Y` gives the morphism of ringed topoi `f.zariskiRingedToposHom`.  Its
direct image and pullback of modules ([Stacks, Tag 03D6]) are those of `f`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.zariskiPushforwardModulesIsoSchemeModules`
* `AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules`

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The direct image of modules along the morphism of Zariski ringed sites of `f` is
`Scheme.Modules.pushforward f`. -/
def zariskiPushforwardToposIso :
    (zariskiRingedSiteHom f).toRingedToposSiteHom.pushforwardTopos ≅
      Scheme.Modules.pushforward.{u} f :=
  Iso.refl _

/-- The direct image of modules along the morphism of Zariski ringed topoi of `f` is
`Scheme.Modules.pushforward f`. -/
def zariskiPushforwardModulesIsoSchemeModules :
    f.zariskiRingedToposHom.pushforwardModules ≅
      Scheme.Modules.pushforward.{u} f :=
  (zariskiRingedSiteHom f).pushforwardToposIsoGeneral ≪≫ zariskiPushforwardToposIso f

/-- The pullback of modules along the morphism of Zariski ringed topoi of `f` is
`Scheme.Modules.pullback f`. -/
def zariskiPullbackModulesIsoSchemeModules :
    f.zariskiRingedToposHom.toModulesHom.pullbackModules ≅ Scheme.Modules.pullback.{u} f :=
  (f.zariskiRingedToposHom.pullbackAdjPushforwardModules.ofNatIsoRight
      (zariskiPushforwardModulesIsoSchemeModules f)).leftAdjointUniq
    (Scheme.Modules.pullbackPushforwardAdjunction.{u} f)

end AlgebraicGeometry.Scheme.Hom
