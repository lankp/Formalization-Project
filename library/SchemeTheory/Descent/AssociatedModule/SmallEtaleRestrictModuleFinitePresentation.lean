/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/
SmallEtaleRestrictModuleFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFinitePresentation
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleQuasicoherentTransfer

/-!
# Finite presentation of quasi-coherent modules on the small étale site

A quasi-coherent module on the small étale site of a scheme `S` is of finite presentation if and
only if its restriction to the small Zariski site is.

## Main results

* `AlgebraicGeometry.SmallEtale.isFinitePresentation_restrictModule_iff`: finite presentation is
  detected on the small Zariski site.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-coherent module on the small étale site of `S` is of finite presentation if and only
if its restriction to the small Zariski site is. -/
theorem isFinitePresentation_restrictModule_iff
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite) :
    SheafOfModules.IsFinitePresentation (R := S.ringCatSheaf)
        ((restrictModule B S hS).obj G) ↔
      G.IsFinitePresentation := by
  rw [isFinitePresentation_associatedModule_iff B S hS ((restrictModule B S hS).obj G)
    (isQuasicoherent_restrictModule B S hS G hG)]
  exact ⟨fun h ↦ DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
      (counitIso B S hS G hG) h,
    fun h ↦ DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
      (counitIso B S hS G hG).symm h⟩

end SmallEtale

end AlgebraicGeometry
