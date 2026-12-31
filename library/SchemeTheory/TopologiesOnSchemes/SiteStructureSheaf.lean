/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SiteStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.Etale.RepresentableSheaves
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.FpqcSmallEtaleSheaf
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver

/-!
# The presheaf of sections of a quasi-coherent module on a site of schemes

## Main results

* `DCAG.Sites.isSheaf_associatedPresheaf_of_isContinuous`: let `C` be a site with a continuous
  functor to the fpqc site of schemes over `S`. If the presheaf of sections of the pullbacks of a
  quasi-coherent module on `S` is an fpqc sheaf, it is a sheaf on `C`.
* `DCAG.Sites.compatiblePreserving_of_preservesPullbacks`: a functor that preserves fibre products
  preserves compatible families.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe w v₁ v₂ u₁ u₂ u

namespace DCAG.Sites

/-- A functor that preserves fibre products preserves compatible families, for every topology on its
target. -/
theorem compatiblePreserving_of_preservesPullbacks {C : Type u₁} [Category.{v₁} C]
    [HasPullbacks C] {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D) (G : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan G] : CompatiblePreserving.{w} K G := by
  refine compatiblePreserving_of_lift K G ?_
  intro Y₁ Y₂ Z g₁ g₂ T f₁ f₂ e
  have h : IsPullback (G.map (pullback.fst g₁ g₂)) (G.map (pullback.snd g₁ g₂))
      (G.map g₁) (G.map g₂) := (IsPullback.of_hasPullback g₁ g₂).map G
  exact ⟨pullback g₁ g₂, pullback.fst g₁ g₂, pullback.snd g₁ g₂, h.lift f₁ f₂ e,
    pullback.condition, h.lift_fst f₁ f₂ e, h.lift_snd f₁ f₂ e⟩

/-- Let `C` be a site with a continuous functor to the fpqc site of schemes over `S`, and let `F` be
a module on `S`. If the presheaf of sections of the pullbacks of `F` is an fpqc
sheaf, it is a sheaf on `C`. -/
theorem isSheaf_associatedPresheaf_of_isContinuous {C : Type (u + 1)} [Category.{u} C]
    (S : Scheme.{u}) (F : S.Modules) (toOver : C ⥤ Over S)
    (J : GrothendieckTopology C)
    [toOver.IsContinuous J (Scheme.fpqcTopology.{u}.over S)]
    (h : Presheaf.IsSheaf (Scheme.fpqcTopology.{u}.over S)
      (quasiCoherentPresheafFunctor S F)) :
    Presheaf.IsSheaf J (associatedPresheaf S F toOver) :=
  toOver.op_comp_isSheaf J _ ⟨_, h⟩

end DCAG.Sites

namespace AlgebraicGeometry.BigEtaleOver

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from the big étale site over `S` to schemes preserves fibre products. -/
instance preservesPullbacks_toScheme :
    PreservesLimitsOfShape WalkingCospan (toScheme B S hS) :=
  comp_preservesLimitsOfShape _ _

end AlgebraicGeometry.BigEtaleOver
