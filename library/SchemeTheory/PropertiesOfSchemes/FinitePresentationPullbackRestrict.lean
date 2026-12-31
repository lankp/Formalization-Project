/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationPullbackRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme

/-!
# Finite presentation over an open, for pullbacks and cokernels

## Main results

* `DCAG.Modules.isFinitePresentation_pullback_on_preimage`: if `F` is of finite presentation over
  `U`, then `g^* F` is over `g ⁻¹ᵁ U`.
* `DCAG.Modules.isFinitePresentation_pullback_cokernel`: if `F` is of finite presentation over
  `f ⁻¹ᵁ U`, then so is the cokernel of a map `G ⟶ F` with `G` of finite type.

## References

* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 0H96](https://stacks.math.columbia.edu/tag/0H96)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Modules

/-- If the restriction of `F` to an open `U` is of finite presentation, then so is the restriction
of `g^* F` to `g ⁻¹ᵁ U`. -/
theorem isFinitePresentation_pullback_on_preimage
    {Y X : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) (U : X.Opens)
    (hfp : ((Scheme.Modules.pullback U.ι).obj F).IsFinitePresentation) :
    ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj
      ((Scheme.Modules.pullback g).obj F)).IsFinitePresentation := by
  let e := ((Scheme.Modules.pullbackComp (g ⁻¹ᵁ U).ι g).app F) ≪≫
    ((Scheme.Modules.pullbackCongr (morphismRestrict_ι g U).symm).app F) ≪≫
    ((Scheme.Modules.pullbackComp (g ∣_ U) U.ι).app F).symm
  exact (SheafOfModules.isFinitePresentation (g ⁻¹ᵁ U).toScheme.ringCatSheaf).prop_of_iso
    e.symm (isFinitePresentation_pullback (g ∣_ U) _ hfp)

/-- Let `α : G ⟶ F` be a map of modules with `G` of finite type. If the restriction of `F` to
`f ⁻¹ᵁ U` is of finite presentation, then so is that of the cokernel of `α`. -/
theorem isFinitePresentation_pullback_cokernel
    {X S : Scheme.{u}} (f : X ⟶ S) (F G : X.Modules)
    [G.IsFiniteType] (U : S.Opens)
    (hF : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation)
    (α : G ⟶ F) :
    ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj (cokernel α)).IsFinitePresentation := by
  let T := Scheme.Modules.pullback (f ⁻¹ᵁ U).ι
  have : (T.obj F).IsFinitePresentation := hF
  have : (T.obj G).IsFiniteType :=
    AlgebraicGeometry.SheafOfModules.pullback_isFiniteType (f ⁻¹ᵁ U).ι.toLRSHom.toShHom G
  have hC : (cokernel (T.map α)).IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_cokernel (T.map α)
  exact (SheafOfModules.isFinitePresentation (f ⁻¹ᵁ U).toScheme.ringCatSheaf).prop_of_iso
    (PreservesCokernel.iso T α).symm hC

end DCAG.Modules
