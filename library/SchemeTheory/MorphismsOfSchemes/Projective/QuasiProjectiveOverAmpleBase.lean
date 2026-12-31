/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/QuasiProjectiveOverAmpleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.TensorLargePowers
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjectiveOfHQuasiProjective
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.LocallyProjective
public import SchemeTheory.MorphismsOfSchemes.ProjectiveBundleProperFiniteType.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.ProperRelativeAmpleProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionTwistGapUniform
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjFromSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.MorphismsOfSchemes.ProductFamilyRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullbackMultiplication
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartPullbackCotensorator
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjRatios
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerIntegerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Powers
public import SchemeTheory.MorphismsOfSchemes.BasisRoute.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleImplications.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartRatioPullback
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleVeroneseRestrict
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistGradedPieces
public import Preliminaries.SheavesOfModules.GradedSectionRing.UnitShiftSectionTensor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeChart
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.ChartSections
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartQcoh
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeTwistPresentation
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.Divisors.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Operations
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.TwistSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureRestriction
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Mathlib.Algebra.DirectSum.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import Preliminaries.SheavesOfModules.TensorExactness
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjBasicOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjLocalizedRingMap
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.SheavesOnSpaces.Basis.ModuleFMap
public import Preliminaries.SheavesOnSpaces.Basis.ModuleRestriction
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.WeightSplittingNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycleMatch
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleFunctorLaws
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjMorphismFromSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionComponent
public import SchemeTheory.PropertiesOfSchemes.QcqsLocalization
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.LocalOnBase
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Algebra
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import SchemeTheory.Schemes.AffinePreimageGluing
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleStructureMorphism
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom
public import SchemeTheory.MorphismsOfSchemes.ChartImmersionFinish.Basic
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.NonnegTruncation
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.BundleTwistVanishing
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.GradedPieces
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.PieceZero
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.VeryAmple
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import SchemeTheory.ConstructionsOfSchemes.TwistInvertibleOverBase.Basic
import Mathlib.Tactic.TFAE

/-!
# Quasi-projectivity over a base carrying an ample invertible sheaf

Over a scheme `S` on which some invertible module is ample, the five conditions of Tag 0B42 on a
morphism `f : X ⟶ S` agree: quasi-projectivity, H-quasi-projectivity, being a quasi-compact open
subscheme of a scheme projective over `S`, finite type together with an ample invertible module on
`X`, and finite type together with an `f`-very ample invertible module.

**Nothing is assumed.** The cycle run here is (1) ⟹ (4) ⟹ (2) ⟹ (1), with (2) ⟹ (3) ⟹ (5) ⟹ (1)
closing the other two conditions, and every step is proved.

An ample module `M` on `S` and a module `L` ample relative to `f` combine, by Tag 0892 part (1),
into an absolutely ample module `L ⊗ f^* M^{⊗ a}` on `X`; and an absolutely ample module on the
source of a morphism of finite type produces, by Tag 01VS, an immersion into `ℙⁿ_S` over `S`. So
quasi-projectivity, H-quasi-projectivity and condition (4) are equivalent with no hypothesis at
all, which is Tag 087S part (2). (1) ⟹ (2) is accordingly proved here rather than cited from Tag
087S, and (5) ⟹ (1) is Tag 01VN against the named twist.

## How (3) is reached and left

(2) ⟹ (3) is Tag 01WA: an H-quasi-projective morphism is a quasi-compact open subscheme of an
H-projective one, and H-projective implies projective.

For (3) ⟹ (5) the source goes through Tag 087S part (1), upgrading the projective morphism
`p : X' ⟶ S` of condition (3) to an H-projective one. That detour is not taken. Condition (3)
hands over a closed immersion `i : X' ⟶ 𝐏(ℰ)` over
`S` — this is what `AlgebraicGeometry.IsProjective` *is* — and `j ≫ i` is then an immersion of `X`
into `𝐏(ℰ)` over `S`, so `(j ≫ i)^* 𝒪_{𝐏(ℰ)}(1)` is `f`-very ample *by the definition* of relative
very ampleness, Tag 01VM. No comparison of `ℙⁿ_S` with `𝐏(𝒪_S^{n+1})` is needed, and so Tag 01VT's
(5) ⟹ (3) — which the source's (2) ⟹ (5) would need in this repository — is not used either.

What (3) ⟹ (5) does need is that `f` be of finite type, which the source gets from "a projective
morphism is of finite type". That is
`AlgebraicGeometry.IsProjective.locallyOfFiniteType` and
`AlgebraicGeometry.IsProjective.quasiCompact` in
`StacksFrontier.AlgebraicGeometry.Morphisms.Projective.FiniteType`, proved there from Tag 07ZY for
the graded algebra `Sym(ℰ)`.

## Main results

* `AlgebraicGeometry.isHQuasiProjective_of_isQuasiProjective`: **Tag 087S part (2)**,
  unconditionally.
* `AlgebraicGeometry.isProjectiveMorphism_of_isProjective`: **Tag 087S part (1)**,
  unconditionally.
* `AlgebraicGeometry.IsProjective.isQuasiProjective_and_isProper`: the forward implication of
  clause (1) of **Tag 0BCL**, from Tag 07RL and Tag 01WC, with no hypothesis on the base.

## Implementation notes

"`f` is of finite type" is the conjunction of `AlgebraicGeometry.LocallyOfFiniteType` and
`AlgebraicGeometry.QuasiCompact`, the spelling of Tag 01T1 that this repository uses throughout.

Invertibility of the module quantified over in conditions (4) and (5) is existentially bound as
data and reinstated as a local instance, because there is nothing for instance synthesis to key on
while the module is being quantified over.

Quasi-compactness of the open immersion of condition (3) is part of the source's condition and is
not derived; it is what makes the quasi-compactness of `f` available in (3) ⟹ (5), `f` being the
composite of that open immersion with a projective morphism.

## References

* [Stacks Project, Tag 0B42](https://stacks.math.columbia.edu/tag/0B42)
* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 0BCL](https://stacks.math.columbia.edu/tag/0BCL)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 01VY](https://stacks.math.columbia.edu/tag/01VY)
* [Stacks Project, Tag 01WA](https://stacks.math.columbia.edu/tag/01WA)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01W6](https://stacks.math.columbia.edu/tag/01W6)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 07RL](https://stacks.math.columbia.edu/tag/07RL)
* [Stacks Project, Tag 07ZY](https://stacks.math.columbia.edu/tag/07ZY)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DCAG.VeryAmpleTwist

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### An ample module on the source -/

/-- **The source of a quasi-projective morphism to a base carrying an ample invertible module
carries one too.** If `L` is ample relative to `f : X ⟶ S` and `M` is ample on `S`, then
`L ⊗ f^* M^{⊗ a}` is ample on `X` for every sufficiently large `a`, by [Stacks, Tag 0892]
part (1). -/
theorem exists_isAmple_of_isQuasiProjective (f : X ⟶ S) (M : S.Modules)
    [DCAG.Ample.IsInvertibleModule S M] (hM : DCAG.Ample.IsAmple S M)
    (hf : IsQuasiProjective f) :
    ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
      letI : DCAG.Ample.IsInvertibleModule X L := hL
      DCAG.Ample.IsAmple X L := by
  obtain ⟨-, L, hL, hample⟩ := hf
  have : DCAG.Ample.IsInvertibleModule X L := hL
  obtain ⟨n, hn⟩ := DCAG.AmplePullbackDatum.exists_threshold_isAmple f L M
    ((DCAG.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple f L).mpr hample) hM
  exact ⟨DCAG.AmplePullbackPart1.tensorPullbackPowModule f L M n, inferInstance, hn n le_rfl⟩

/-- **A morphism of finite type whose source carries an ample invertible module is
H-quasi-projective.** [Stacks, Tag 01VS] produces an immersion `i : X ⟶ ℙⁿ_S` over `S`, and it is
quasi-compact because `f` is and `ℙⁿ_S ⟶ S` is separated. No hypothesis on the base is used. -/
theorem isHQuasiProjective_of_exists_isAmple (f : X ⟶ S) (hft : LocallyOfFiniteType f)
    (hqc : QuasiCompact f)
    (h : ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
      letI : DCAG.Ample.IsInvertibleModule X L := hL
      DCAG.Ample.IsAmple X L) :
    IsHQuasiProjective f := by
  obtain ⟨L, hL, hample⟩ := h
  have : DCAG.Ample.IsInvertibleModule X L := hL
  have := hft
  obtain ⟨d₀, -, hd⟩ :=
    DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple f L hample
  obtain ⟨n, i, hi, hif, -⟩ := hd d₀ le_rfl
  rw [← DCAG.HProjective.over_projectiveSpaceOver] at hif
  exact DCAG.HProjective.isHQuasiProjective_of_hasHProjectiveImmersion hqc
    ⟨projectiveSpaceOver n S, projectiveSpaceOver n S ↘ S, i, hi, hif,
      DCAG.HProjective.isHProjective_over n S⟩

/-- **An H-quasi-projective morphism is quasi-projective**, at the `IsQuasiProjective` spelling of
relative ampleness. This is [Stacks, Tag 01VY], transported along
`AlgebraicGeometry.isQuasiProjective_iff_hProjectiveIsQuasiProjective`. -/
theorem isQuasiProjective_of_isHQuasiProjective (f : X ⟶ S) (hf : IsHQuasiProjective f) :
    IsQuasiProjective f :=
  (isQuasiProjective_iff_hProjectiveIsQuasiProjective f).mpr
    (DCAG.HProjective.isQuasiProjective_of_isHQuasiProjective f hf)

/-! ### Stacks Tag 087S -/

/-- **A projective morphism is quasi-projective and proper.**

This is the forward implication of clause (1) of [Stacks, Tag 0BCL]. Unlike the equivalence there
it needs no hypothesis on the base at all: quasi-projectivity is [Stacks, Tag 07RL], at
`AlgebraicGeometry.IsProjective.isQuasiProjective`, and properness is [Stacks, Tag 01WC], at
`AlgebraicGeometry.IsProjective.isProper`, and both are proved in this repository with no
condition on `S`. -/
theorem IsProjective.isQuasiProjective_and_isProper {f : X ⟶ S} (hf : IsProjective f) :
    IsQuasiProjective f ∧ IsProper f :=
  ⟨hf.isQuasiProjective, hf.isProper⟩

/-- **Stacks Project, Tag 087S, part (2). Over a base carrying an ample invertible module, a
quasi-projective morphism is H-quasi-projective.**

The relatively ample module of quasi-projectivity and the ample module on the base combine into an
absolutely ample module on `X` by [Stacks, Tag 0892] part (1), and [Stacks, Tag 01VS] turns that
into a quasi-compact immersion into `ℙⁿ_S` over `S`. -/
@[stacks 087S "part (2)"]
theorem isHQuasiProjective_of_isQuasiProjective (f : X ⟶ S) (M : S.Modules)
    [DCAG.Ample.IsInvertibleModule S M] (hM : DCAG.Ample.IsAmple S M)
    (hf : IsQuasiProjective f) : IsHQuasiProjective f :=
  isHQuasiProjective_of_exists_isAmple f hf.1.1 hf.1.2
    (exists_isAmple_of_isQuasiProjective f M hM hf)

/-- **Stacks Project, Tag 087S, part (1). Over a base carrying an ample invertible module, a
projective morphism is H-projective.**

`AlgebraicGeometry.IsProjective.isQuasiProjective_and_isProper` makes `f` quasi-projective and
proper, from [Stacks, Tag 07RL] and [Stacks, Tag 01WC]; part (2) makes it H-quasi-projective; and
clause (2) of [Stacks, Tag 0BCL] turns H-quasi-projective and proper into H-projective. Nothing is
assumed beyond the source's hypothesis that `M` is an ample invertible module on `S`. -/
@[stacks 087S "part (1)"]
theorem isProjectiveMorphism_of_isProjective
    (f : X ⟶ S) (M : S.Modules) [DCAG.Ample.IsInvertibleModule S M]
    (hM : DCAG.Ample.IsAmple S M) (hf : IsProjective f) : IsProjectiveMorphism f := by
  obtain ⟨hqp, hproper⟩ := hf.isQuasiProjective_and_isProper
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
    ⟨isHQuasiProjective_of_isQuasiProjective f M hM hqp, hproper⟩

end AlgebraicGeometry

end
