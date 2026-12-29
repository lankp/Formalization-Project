/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeTensorNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardBounds
public import Preliminaries.CohomologyOfSheaves.Cohomology.ColimitsHigherDirect.CohomologyOfOpen
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Preliminaries.SitesAndSheaves.CechComplex
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.ComparisonToDerivedSections
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplex
public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOnSites.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.LocalCohomology.LowDegree
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.CohomologyAboveADegree

/-!
# Naturality of the top-degree tensor identification (draft)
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
    (fun x => (TStructure.t.truncGE d).map (inv ((TStructure.t.truncLTι (d + 1)).app K)) ≫ x) hφ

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
