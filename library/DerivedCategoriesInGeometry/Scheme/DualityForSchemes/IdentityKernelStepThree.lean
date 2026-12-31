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
# Uniqueness of the identity Fourier-Mukai kernel: Tag 0G0E

Let `k` be a field, let `X` be a smooth proper `k`-scheme and let `K` be a perfect object of
`D(𝒪_{X ×_k X})`.  If the Fourier-Mukai functor `Φ_K` induces on `D_perf(𝒪_X)` an endofunctor
isomorphic to the identity, then `K ≅ Δ_*𝒪_X`.  This file completes the third step of the
source's proof and assembles the four steps into [Stacks, Tag 0G0E].

## Main results

* `AlgebraicGeometry.nonempty_derivedPushforwardSingleIso_of_isFinite_subschemeι` —
  `R p_*(𝒦[0]) ≅ (p_*𝒦)[0]` for a module whose scheme-theoretic support is finite over the
  target, `p` being affine there even when it is not affine.

## Implementation notes

*Why the degree-zero pushforward is available.* `pr_2` is not affine, and the library has
`H^0(R f_*(M[0])) ≅ f_*M` only for an affine morphism and for a closed embedding. It is not needed
in that generality: `𝒦` is the direct image along the closed immersion `i` cutting out its
annihilator ideal of a quasi-coherent module `𝒢`
(`Scheme.Modules.exists_isQuasicoherent_isFiniteType_pushforward_annihilatorIdeal`), and `i ≫ pr_2`
is finite by `DCAG.Duality.isFinite_subschemeι_comp_snd`, hence affine. So
`R pr_{2,*}(𝒦[0]) ≅ R pr_{2,*}(R i_*(𝒢[0])) ≅ R(i ≫ pr_2)_*(𝒢[0]) ≅ ((i ≫ pr_2)_*𝒢)[0]` and
`(i ≫ pr_2)_*𝒢 ≅ pr_{2,*}𝒦`.

*The invertibility.*  `Φ_K(𝒪_X[0]) ≅ 𝒪_X[0]` reads `R pr_{2,*}K ≅ 𝒪_X[0]` once
`L pr_1^*𝒪_X[0]` is identified with `𝒪_{X × X}[0]` — `pr_1` is flat, so this is
`AlgebraicGeometry.derivedPullbackSingleIsoOfFlat` followed by
`DCAG.PullbackAlgebra.pullbackUnitIso` — and the structure sheaf in degree zero is the
monoidal unit, `AlgebraicGeometry.dtenLeftUnitIso`.  With the previous paragraph this gives
`(pr_{2,*}𝒦)[0] ≅ 𝒪_X[0]`, hence `pr_{2,*}𝒦 ≅ 𝒪_X` by `H^0`, hence invertibility.

*The assembly.*  Steps 1 and 2 put `K` in the heart, so `K ≅ 𝒦[0]`; step 3 is
[Stacks, Tag 0FZP] at `𝒦` and `pr_2`, whose two hypotheses are the finiteness and the
invertibility above; and step 4 is
`DCAG.Duality.iso_diagonalFourierMukaiKernel_of_exists_section`.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
* [Stacks Project, Tag 0FZP](https://stacks.math.columbia.edu/tag/0FZP)
* [Stacks Project, Tag 05JU](https://stacks.math.columbia.edu/tag/05JU)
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
