/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/ProjectiveJacobian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.BasisSumExtend
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.DepthBound
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedRegularModule
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomogeneousComponent
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.StageUnion
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.Topology.Dimension.CodimensionOpen
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.Cokernel
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.GradedSplitting
public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.ClosedSubschemeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.ProductOverBase
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.PreimageUniformBound
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.GlobalSectionScalar
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.StructureRestriction
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.ComparisonNatural
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceTwist
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.InvertibleTwists
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Descent.EtaleLocal.Properties
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Divisors.PullbackUnit
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.Divisors.ZeroSchemeIntegral
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ClosureRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.AssociatedPointsPullback
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Immersion
public import SchemeTheory.MorphismsOfSchemes.Smooth.GeometricallyIrreducible
public import SchemeTheory.MorphismsOfSchemes.SyntomicBaseChange.Basic
public import SchemeTheory.PicardSchemesOfCurves.Curves.PrescribedLowCohomologyFieldExtension
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Representable
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FieldTranslates
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.JacobianParametrization
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.RigidifiedPicardDegree
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.EnriquesSeveriZariski.Multiplication
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.RelativeCycles.SmoothSupportClopen
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.IdealSheafComapPullback
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.ClosurePointDimension
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.LiftInvertible.Surjective
public import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
public import SchemeTheory.Varieties.NumericalIntersections.AsymptoticRiemannRoch
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardRepresentable
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardZeroRepresentable
import SchemeTheory.Varieties.PicardScheme.Jacobian.PicardZeroAbelianVariety

/-!
# The degree-zero Picard functor of a curve is an abelian variety

Let $X$ be a smooth proper curve over a separably closed field $k$ with a rational point $\sigma$.
The functor $\operatorname{Pic}^0_{X/k,\sigma}$ of the rigidified classes of degree zero is
represented by a smooth group scheme over $k$, the component of degree zero of the Picard scheme.
It is an abelian variety, the Jacobian of $X$.

## Main results

* `DCAG.RigidifiedPicard.exists_smooth_grp_iso_functorZero`: the smooth group scheme.
* `DCAG.RigidifiedPicard.exists_isAbelianVariety_iso_functorZero`: the abelian variety.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RigidifiedPicard

/-- The functor $\operatorname{Pic}^0_{X/k,\sigma}$ of a smooth proper geometrically irreducible
curve over a separably closed field $k$ with a rational point is represented by a smooth group
scheme over $k$. -/
theorem exists_smooth_grp_iso_functorZero {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [GeometricallyIrreducible f]
    [SmoothOfRelativeDimension 1 f]
    (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    ∃ A : Grp (Over (Spec (.of k))), Nonempty (yonedaGrp.obj A ≅ functorZero f hdim σ hσ) ∧
      Smooth A.X.hom := by
  obtain ⟨P, ⟨e⟩, hP⟩ := exists_smooth_grp_iso_functor f σ hσ
  obtain ⟨A, hA, h⟩ := exists_grp_iso_functorZero f hdim σ hσ P e
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  exact ⟨A, hA, h @Smooth (SmoothOfRelativeDimension.smooth (genus f) P.X.hom)⟩

/-- The functor $\operatorname{Pic}^0_{X/k,\sigma}$ of a smooth proper geometrically irreducible
curve over a separably closed field $k$ with a rational point is represented by an abelian variety
over $k$. -/
theorem exists_isAbelianVariety_iso_functorZero {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [GeometricallyIrreducible f]
    [SmoothOfRelativeDimension 1 f]
    (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    ∃ A : Grp (Over (Spec (.of k))), Nonempty (yonedaGrp.obj A ≅ functorZero f hdim σ hσ) ∧
      IsAbelianVariety k A.X := by
  obtain ⟨A, ⟨e⟩, hA⟩ := exists_smooth_grp_iso_functorZero f hdim σ hσ
  exact ⟨A, ⟨e⟩, isAbelianVariety_of_iso_functorZero_field f hdim σ hσ e
    (isCurve_of_smoothOfRelativeDimension_one f).topologicalKrullDim_eq_one.le⟩

end DCAG.RigidifiedPicard

end
