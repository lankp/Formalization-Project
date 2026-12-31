/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulesTensorQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentTensorProduct
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.UliftSectionsSelf
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive

/-!
# Tensor products of quasi-coherent modules on an algebraic space

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorObj`: the tensor product of two
  quasi-coherent modules is quasi-coherent.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The tensor product `tensorModule` of two modules is their product in the monoidal category of
modules. -/
noncomputable def tensorModuleIso (M N : Modules.{u, u} B S hS F hF) :
    tensorModule B S hS F hF M N ≅ M ⊗ N :=
  letI := SheafOfModules.isLocallyInjective_id_structure
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
  letI := SheafOfModules.isLocallySurjective_id_structure
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
  ((PresheafOfModules.sheafification
      (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).obj)).mapIso
        (PresheafOfModules.uliftSectionsSelfIso (PresheafOfModules.tensorObj M.val N.val))) ≪≫
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso (structureSheaf B S hS F hF) M N).symm ≪≫
    (modulesTensorObjIso B S hS F hF M N).symm

/-- The tensor product of two quasi-coherent modules on an algebraic space is quasi-coherent
([Stacks, Tag 03M1] (5)). -/
theorem isQuasicoherentOnSite_tensorObj (M N : Modules.{u, u} B S hS F hF)
    [M.IsQuasicoherentOnSite] [N.IsQuasicoherentOnSite] :
    (M ⊗ N).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso (tensorModuleIso B S hS F hF M N)
    (isQuasicoherentOnSite_tensorModule B S hS F hF M N inferInstance inferInstance)

end AlgebraicGeometry.Space
