/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/SmallEtaleRestrictModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Presheaf.PushforwardIndexIso
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms

/-!
# Pullback of quasi-coherent modules on small étale sites of schemes

For a morphism `a : X ⟶ Y` of schemes, `ε_a` is the morphism of their small étale sites.

## Main definitions

* `AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso`: for a quasi-coherent module `𝒢` on
  the small étale site of `Y`, an isomorphism `a^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}`.

## Main results

* `AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pullback`: the pullback along `ε_a` of a
  quasi-coherent module is quasi-coherent.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (a : X ⟶ Y)

/-- The pullback along `ε_a` of a quasi-coherent module on the small étale site of `Y` is
quasi-coherent. -/
theorem isQuasicoherentOnSite_pullback
    (N : SheafOfModules.{u} (structureSheaf B Y.obj Y.property))
    (hN : N.IsQuasicoherentOnSite) :
    ((SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).obj
      N).IsQuasicoherentOnSite :=
  have h₁ : SheafOfModules.IsQuasicoherent (R := Y.obj.ringCatSheaf)
      ((restrictModule B Y.obj Y.property).obj N) :=
    isQuasicoherent_restrictModule B Y.obj Y.property N hN
  have _h₂ : IsIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N) :=
    isIso_counit B Y.obj Y.property N hN h₁
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (associatedModuleObjBaseChangeIso B a ((restrictModule B Y.obj Y.property).obj N) ≪≫
      (SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).mapIso
        (asIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N)))
    (isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B X.obj X.property _
      (DCAG.Modules.isQuasicoherent_pullback (schemeHom B a) _ h₁))

/-- For a quasi-coherent module `𝒢` on the small étale site of `Y`, the isomorphism
`a^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}`. -/
noncomputable def restrictModulePullbackObjIso
    (N : SheafOfModules.{u} (structureSheaf B Y.obj Y.property))
    (hN : N.IsQuasicoherentOnSite) :
    (Scheme.Modules.pullback (schemeHom B a)).obj
        ((restrictModule B Y.obj Y.property).obj N) ≅
      (restrictModule B X.obj X.property).obj
        ((SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).obj N) :=
  have h₁ : SheafOfModules.IsQuasicoherent (R := Y.obj.ringCatSheaf)
      ((restrictModule B Y.obj Y.property).obj N) :=
    isQuasicoherent_restrictModule B Y.obj Y.property N hN
  have _hu : IsIso ((associatedModuleAdjunction B X.obj X.property).unit.app
      ((Scheme.Modules.pullback (schemeHom B a)).obj
        ((restrictModule B Y.obj Y.property).obj N))) :=
    unitIsoOnQuasicoherent B X.obj X.property
      ⟨_, DCAG.Modules.isQuasicoherent_pullback (schemeHom B a) _ h₁⟩
  have _hc : IsIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N) :=
    isIso_counit B Y.obj Y.property N hN h₁
  asIso ((associatedModuleAdjunction B X.obj X.property).unit.app
      ((Scheme.Modules.pullback (schemeHom B a)).obj
        ((restrictModule B Y.obj Y.property).obj N))) ≪≫
    (restrictModule B X.obj X.property).mapIso
      (associatedModuleObjBaseChangeIso B a ((restrictModule B Y.obj Y.property).obj N) ≪≫
        (SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).mapIso
          (asIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N)))

end AlgebraicGeometry.SmallEtale

end
