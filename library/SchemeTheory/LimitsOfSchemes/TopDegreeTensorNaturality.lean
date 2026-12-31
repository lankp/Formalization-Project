/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeTensorNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaPerfect
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroUnconditional
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Naturality of the pullback comparison of a single complex
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DerivedCategory CategoryTheory.Pretriangulated

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens

/-- The comparison `Lf^*(M[d]) ⟶ (f^*M)[d]` is natural in `M`. -/
theorem derivedToOrdinaryPullbackSingle_naturality {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    {M M' : SheafOfModules.{u} (structureSheafRing Y)} (g : M ⟶ M') (d : ℤ) :
    (derivedPullback f).map ((singleFunctor _ d).map g) ≫ derivedToOrdinaryPullbackSingle f M' d =
      derivedToOrdinaryPullbackSingle f M d ≫
        (singleFunctor _ d).map ((RingedSpaceModuleAdjunction.modulePullback f).map g) := by
  have h1 := (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing Y)) d).hom.naturality g
  have h2 := (derivedPullbackComparison f).naturality
    ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).map g)
  have h3 := ((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategorySingleFunctor
    d).hom.naturality g
  have h4 := (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing X)) d).inv.naturality
    ((RingedSpaceModuleAdjunction.modulePullback f).map g)
  simp only [Functor.comp_map] at h1 h2 h3 h4
  simp only [derivedToOrdinaryPullbackSingle, Category.assoc]
  rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, reassoc_of% h2,
    ← Functor.map_comp_assoc Qh, h3, Functor.map_comp_assoc, h4]

/-- The identification `τ^{≥ d} K ≅ (H^d K)[-d]` for `K` living in degrees `≤ d` is natural. -/
theorem truncGEIsoSingleHomology_hom_naturality {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K K' : DerivedCategory C} (α : K ⟶ K') (d : ℤ)
    (hK : TStructure.t.IsLE K d) (hK' : TStructure.t.IsLE K' d) :
    (TStructure.t.truncGE d).map α ≫ (truncGEIsoSingleHomology K' d hK').hom =
      (truncGEIsoSingleHomology K d hK).hom ≫
        (singleFunctor C d).map ((homologyFunctor C d).map α) := by
  have : IsIso ((TStructure.t.truncLTι (d + 1)).app K) :=
    (TStructure.t.isLE_iff_isIso_truncLTι_app d (d + 1) rfl K).1 hK
  have : IsIso ((TStructure.t.truncLTι (d + 1)).app K') :=
    (TStructure.t.isLE_iff_isIso_truncLTι_app d (d + 1) rfl K').1 hK'
  have hι : inv ((TStructure.t.truncLTι (d + 1)).app K) ≫ (TStructure.t.truncLT (d + 1)).map α =
      α ≫ inv ((TStructure.t.truncLTι (d + 1)).app K') := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact ((TStructure.t.truncLTι (d + 1)).naturality α)
  have hφ := (truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) d).hom.naturality α
  simp only [truncGEIsoSingleHomology, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
    asIso_inv, Iso.app_hom, Functor.comp_map] at hφ ⊢
  rw [← Category.assoc, ← Functor.map_comp, ← hι, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg
    (fun x ↦ (TStructure.t.truncGE d).map (inv ((TStructure.t.truncLTι (d + 1)).app K)) ≫ x) hφ

/-- `homologySingleIso` is natural. -/
theorem homologySingleIso_hom_naturality {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {N N' : C} (β : N ⟶ N') (d : ℤ) :
    (homologyFunctor C d).map ((singleFunctor C d).map β) ≫ (homologySingleIso N' d).hom =
      (homologySingleIso N d).hom ≫ β := by
  have h1 := homologyFunctorFactors_hom_naturality ((CochainComplex.singleFunctor C d).map β) d
  have h2 := HomologicalComplex.singleObjHomologySelfIso_hom_naturality
    (ComplexShape.up ℤ) d β
  exact DCAG.DegreeZeroTensor.two_sq _ _ _ _ _ _ _ h1 h2

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end
