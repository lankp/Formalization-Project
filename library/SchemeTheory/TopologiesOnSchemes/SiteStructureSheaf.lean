/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SiteStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# The sheaf condition for the structure presheaf of a site of schemes

Let `S` be a scheme and let a site of schemes over `S` be given by a functor
`toOver : C ⥤ Over S`.  Its structure presheaf `DCAG.Sites.structurePresheaf S toOver` of
global functions is a sheaf of rings as soon as the restriction along `toOver` of the presheaf
of *types* of global functions is a sheaf.  Since global functions are a sheaf for the fpqc
topology, this reduces the sheaf condition on any of the standard sites to the comparison of
its topology with the fpqc topology.

A second form of the same reduction asks instead that the canonical functor to all schemes be
compatible-preserving and cover preserving for the fpqc topology.  Compatible-preservation is
automatic for a site with fibre products whose canonical functor preserves them, which is
`DCAG.Sites.compatiblePreserving_of_preservesPullbacks`; both inputs are assembled below for
the big étale site.

The same restriction argument applies to the presheaf of global sections of the pullback of a
quasi-coherent module `F` on `S`, whose sheaf condition is the coefficient half of Tag 03DX.
The associated module `Fᵃ` itself is `DCAG.Sites.siteAssociatedModule`.

## Main results

* `DCAG.Sites.compatiblePreserving_of_preservesPullbacks`: a functor out of a category with
  fibre products which preserves them is compatible-preserving for any topology on the target.
* `DCAG.Sites.isSheaf_associatedPresheaf_of_isContinuous`: Tag 03DT, the fpqc sheaf condition
  for the presheaf of pullback sections, gives the sheaf condition for the associated presheaf
  on any site whose canonical functor is continuous.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe w v₁ v₂ u₁ u₂ u

namespace DCAG.Sites

/-! ### The descent argument through compatible preservation -/

/-- A functor out of a category with fibre products which preserves them is
compatible-preserving for any topology on its target. -/
public theorem compatiblePreserving_of_preservesPullbacks {C : Type u₁} [Category.{v₁} C]
    [HasPullbacks C] {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D) (G : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan G] : CompatiblePreserving.{w} K G := by
  refine compatiblePreserving_of_lift K G ?_
  intro Y₁ Y₂ Z g₁ g₂ T f₁ f₂ e
  have h : IsPullback (G.map (pullback.fst g₁ g₂)) (G.map (pullback.snd g₁ g₂))
      (G.map g₁) (G.map g₂) := (IsPullback.of_hasPullback g₁ g₂).map G
  exact ⟨pullback g₁ g₂, pullback.fst g₁ g₂, pullback.snd g₁ g₂, h.lift f₁ f₂ e,
    pullback.condition, h.lift_fst f₁ f₂ e, h.lift_snd f₁ f₂ e⟩

/-- If the presheaf of pullback sections of Tag 03DS is an fpqc sheaf on all schemes over `S`, then
its restriction along a functor that is continuous for the fpqc topology of the schemes over `S` is
a sheaf on the site. -/
public theorem isSheaf_associatedPresheaf_of_isContinuous {C : Type (u + 1)} [Category.{u} C]
    (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent] (toOver : C ⥤ Over S)
    (J : GrothendieckTopology C)
    [toOver.IsContinuous J (Scheme.fpqcTopology.{u}.over S)]
    (h : Presheaf.IsSheaf (Scheme.fpqcTopology.{u}.over S)
      (quasiCoherentPresheafFunctor S F)) :
    Presheaf.IsSheaf J (associatedPresheaf S F toOver) :=
  toOver.op_comp_isSheaf J _ ⟨_, h⟩

end DCAG.Sites

namespace AlgebraicGeometry.BigEtaleOver

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The big étale site -/

/-- The canonical functor from the big étale category over `S` to all schemes preserves fibre
products. -/
public instance preservesPullbacks_toScheme :
    PreservesLimitsOfShape WalkingCospan (toScheme B S hS) :=
  comp_preservesLimitsOfShape _ _

/-! #### The sheaf condition for the associated presheaf, from Tag 03DT -/

end AlgebraicGeometry.BigEtaleOver

end
