/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/SmallEtaleAssociatedModulePicard.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Sheaf.PicardTransport
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAssociatedModuleMonoidal
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# The associated étale module of a tensor product

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModulePicardUnitIso`,
  `AlgebraicGeometry.SmallEtale.associatedModuleTensorIso'`: the étale sheaf of modules associated
  to a sheaf of modules on a scheme respects the structure sheaf and tensor products.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry.Scheme (ringCatIsSheaf)

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The étale sheaf of modules associated to `𝒪_S` is the étale structure sheaf. -/
def associatedModulePicardUnitIso :
    DCAG.SheafOfModules.Picard.UnitIso S.presheaf (ringCatIsSheaf S)
      (commRingStructureSheaf B S hS).obj (structure_isSheaf B S hS)
      (associatedModule B S hS) :=
  @asIso _ _ _ _ _ (isIso_pullbackObjUnitToUnit B S hS)

/-- The étale sheaf of modules associated to a tensor product is the tensor product of the
associated sheaves. -/
def associatedModuleTensorIso' :
    DCAG.SheafOfModules.Picard.TensorIso S.presheaf (ringCatIsSheaf S)
      (commRingStructureSheaf B S hS).obj (structure_isSheaf B S hS)
      (associatedModule B S hS) := fun L N ↦
  associatedModuleTensorIso B S hS L N

variable [∀ V : S.Opens, ((Opens.grothendieckTopology S).over V).WEqualsLocallyBijective
    AddCommGrpCat.{u}]
  [∀ V : SmallEtale B S hS, ((topology B S hS).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The group structure of the Picard group of the Zariski site of `S`. -/
local instance zariskiPicardAddCommGroup :
    AddCommGroup (DCAG.SheafOfModules.Picard.PicardGroup S.presheaf
      (ringCatIsSheaf S)) :=
  DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup S.presheaf (ringCatIsSheaf S)

/-- The group structure of the Picard group of the small étale site of `S`. -/
local instance etalePicardAddCommGroup :
    AddCommGroup (DCAG.SheafOfModules.Picard.PicardGroup (commRingStructureSheaf B S hS).obj
      (structure_isSheaf B S hS)) :=
  DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup (commRingStructureSheaf B S hS).obj
    (structure_isSheaf B S hS)

end AlgebraicGeometry.SmallEtale
