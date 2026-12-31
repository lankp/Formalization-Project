/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityKernelStepThree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelComorphism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelFiniteSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.FlatSingleTensorHomology
public import SchemeTheory.CohomologyOfSchemes.Duality.IdentityKernelBoxVanishing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.Divisors.PuncturedSpectrumAffineCriterion
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.MorphismsOfSchemes.PullbackExtension.Basic
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantDisjoint.PieceAssembly.BaseChangePieces
public import SchemeTheory.ChowHomologyAndChernClasses.GysinGysinCommute
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.ChowHomologyAndChernClasses.RegularImmersion
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import SchemeTheory.PropertiesOfSchemes.ReducedFiniteLocallyFree
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SymGenNatural
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SubbundleZeroScheme
public import Preliminaries.DerivedCategories.DerivedCategory.KGroup
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import Preliminaries.SheavesOfModules.LocallyFreeRetract
public import SchemeTheory.Divisors.Transform.PerfectComplexCharts
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafFromAffineFamily
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.FittingRank.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpen
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.Divisors.PerfectHomomorphism
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DerivedTwist
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Divisors.InvertibleLocal.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjClosedImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreEulerCharacteristic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import SchemeTheory.ConstructionsOfSchemes.Stalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.Equivalence
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.CohomologyOfSchemes.CoefficientNat.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCechAcyclic.Basic
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Absolute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.ThickeningQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal

/-!
# The derived direct image of a module with finite support

The morphism `p` need not be affine. It is affine on the closed subscheme cut out by the annihilator
ideal of `𝒦`, from which `𝒦` is a direct image.

## Main results

* `AlgebraicGeometry.nonempty_derivedPushforwardSingleIso_of_isFinite_subschemeι`: `R p_*(𝒦[0]) ≅
  (p_*𝒦)[0]` for a module whose scheme-theoretic support is finite over the target.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- **`R p_*(𝒦[0]) ≅ (p_*𝒦)[0]` for a module whose scheme-theoretic support is finite over the
target.**  `p` need not be affine: it is affine on the closed subscheme cut out by the
annihilator ideal of `𝒦`, from which `𝒦` is a direct image. -/
theorem nonempty_derivedPushforwardSingleIso_of_isFinite_subschemeι
    {W Y : Scheme.{u}} (p : W ⟶ Y) (𝒦 : W.Modules) [𝒦.IsQuasicoherent] [𝒦.IsFiniteType]
    [IsFinite ((Scheme.Modules.annihilatorIdeal 𝒦).subschemeι ≫ p)] :
    Nonempty ((derivedPushforward p.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj 𝒦) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj
        ((Scheme.Modules.pushforward p).obj 𝒦)) := by
  obtain ⟨G, hGqc, hGft, ⟨e⟩⟩ :=
    Scheme.Modules.exists_isQuasicoherent_isFiniteType_pushforward_annihilatorIdeal 𝒦
  refine ⟨(derivedPushforward p.toLRSHom.toShHom).mapIso
      ((DerivedCategory.singleFunctor W.Modules 0).mapIso e.symm ≪≫
        (DCAG.Thickenings.derivedPushforwardSingleIso
          (Scheme.Modules.annihilatorIdeal 𝒦).subschemeι.toLRSHom.toShHom
          (Scheme.Modules.annihilatorIdeal 𝒦).subschemeι.isClosedEmbedding G).symm) ≪≫
    (derivedPushforwardCompIso
      (Scheme.Modules.annihilatorIdeal 𝒦).subschemeι.toLRSHom.toShHom
      p.toLRSHom.toShHom).app _ ≪≫
    (DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso
      ((Scheme.Modules.annihilatorIdeal 𝒦).subschemeι ≫ p) 0 G hGqc).symm ≪≫
    (DerivedCategory.singleFunctor Y.Modules 0).mapIso
      (((Scheme.Modules.pushforwardComp
        (Scheme.Modules.annihilatorIdeal 𝒦).subschemeι p).app G).symm ≪≫
        (Scheme.Modules.pushforward p).mapIso e)⟩

end AlgebraicGeometry

end
