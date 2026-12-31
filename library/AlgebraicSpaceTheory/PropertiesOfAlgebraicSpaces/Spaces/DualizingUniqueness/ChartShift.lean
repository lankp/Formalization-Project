/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualizingUniqueness/ChartShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DualizingUniqueness.ChartBridge
public import Preliminaries.Categories.Localization.ExtendFromResolutions
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionReduction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedBoundedAboveLocal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomExactness
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomothetyOfUnitHom
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalRingStalks
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.StrictlyPerfect.BoundedAboveHomComparison
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.WeakSerreAcrossTopologies
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedBiduality
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Perfect.LocalShiftOfInvertible
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.CommutativeAlgebra.Ext.DerivedFiniteness
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryBounds
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomMapLeftConjugate
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardAlongDenseSubsite
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleProjectiveDetection
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteComplexEulerCharacteristic
public import Preliminaries.MoreOnAlgebra.Perfect.ModelIndependence
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.BaseLocalization
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupportInternalHom
public import Preliminaries.SheavesOfModules.StalkRestrictScalars
public import Preliminaries.SitesAndSheaves.Point.OpensConservativeFamily
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.UniformVanishing.Basic
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.EtaleCohomology.Picard.ZariskiSiteFirstCohomology
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Noetherian
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.Sheaves.SectionsWithSupport.QuasiCompactOpenIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.TildeFlat
public import SchemeTheory.Schemes.Modules.AffineInternalHom
public import SchemeTheory.Schemes.Valuative.Specialization
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry

/-!
# Factorization of a morphism through the counit of an equivalence

For an equivalence of categories `e : C ≌ D`, a morphism `c' ⟶ e.functor.obj U` factors through the
inverse of the counit at `c'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

variable {B S hS X}

/-- For an equivalence `e : C ≌ D`, a morphism `g : c' ⟶ e.functor.obj U` factors as
`e.counitInv.app c'` followed by the image under `e.functor` of
`e.inverse.map g ≫ e.unitInv.app U`. -/
theorem eq_counitInv_comp_map {C D : Type*} [Category C] [Category D] (e : C ≌ D) {c' : D} {U : C}
    (g : c' ⟶ e.functor.obj U) :
    g = e.counitInv.app c' ≫ e.functor.map (e.inverse.map g ≫ e.unitInv.app U) := by
  rw [Functor.map_comp, Equivalence.fun_inv_map, ← Equivalence.counit_app_functor]
  simp

end AlgebraicGeometry.Space
