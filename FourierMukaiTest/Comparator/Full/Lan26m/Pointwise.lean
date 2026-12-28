/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Affine.Defs
import FourierMukai.AlgebraicSpace.Birational.Defs
import FourierMukai.AlgebraicSpace.Coherent.Supported.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Defs
import FourierMukai.AlgebraicSpace.FieldSpaceRingHom.Defs
import FourierMukai.AlgebraicSpace.Localization.Defs
import FourierMukai.AlgebraicSpace.OverRat.Defs
import FourierMukai.AlgebraicSpace.QuasiExcellent.Defs
import FourierMukai.AlgebraicSpace.ZariskiSite.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.DirectImageLocalization.AcyclicChain.Defs
import FourierMukai.DirectImageLocalization.BaseIdeal.Defs
import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.DirectImageLocalization.Koszul.Defs
import FourierMukai.DirectImageLocalization.Limits.Defs
import FourierMukai.DirectImageLocalization.Linear.Defs
import FourierMukai.DirectImageLocalization.LocalReduction.Defs
import FourierMukai.DirectImageLocalization.ZariskiSite.Defs
import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense.Defs
import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorFunctions.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyBig.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.KummerCover.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LogResolution.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.Toric.Space.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingSheafProductFactor
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.ShriekComposition
import StacksFrontier.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.FiniteTwistedInverseImage
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekEtale
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Containing
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.BlowupPropernessAndStrictTransformImage
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionStructureSheafCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealOrderIso
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissageFiltration
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.FormalFunctionsGeometricStalk
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackCompositionPullbackData
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTopDegree
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSingleCounit
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import StacksFrontier.CategoryTheory.Triangulated.Quotient
import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.RingTheory.Dualizing.Complex
import StacksFrontier.RingTheory.Excellent.Basic
import StacksFrontier.RingTheory.Henselian.HenselizationCompletion
import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization
import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular
import StacksFrontier.RingTheory.Regular.RegularRingHom
import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParameters
import FourierMukai.AlgebraicSpace.Coherent.OpenRestriction
import FourierMukai.DirectImageLocalization.Excision
import FourierMukai.DirectImageLocalization.OpenQuotient
import FourierMukai.DirectImageLocalization.PhantomCriterion
import FourierMukai.DirectImageLocalization.PointwiseAffine
import FourierMukai.DirectImageLocalization.PointwiseCriterion
import FourierMukai.DirectImageLocalization.RegularBase
import FourierMukai.DirectImageLocalization.SmallerSupport
import FourierMukai.DirectImageLocalization.SquareGluing
import FourierMukai.DirectImageLocalization.SupportedRestriction

/-!
# The solution of the third-tier comparator for [Lan26m]: pointwise criteria

The statements of `Preprints/Full/Lan26m.lean` on when the functor on the Verdier
quotient is fully faithful (Section 4), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
open FourierMukai.DirectImageLocalization
open FourierMukai.IntegralTransform FourierMukai.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

section

attribute [-instance] modules_abelian

section Pointwise

attribute [local instance] pointTopology

/-- **Remark 4.2 (1)**, by
`FourierMukai.DirectImageLocalization.toSupportedQuotient_map_eq_zero_iff`. -/
theorem rem_pointwise_setup_quotients_morphisms (f : Y ⟶ X) {T : Set (Pts X)}
    {A A' : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (φ : A ⟶ A') :
    (toSupportedQuotient f T).map φ = 0 ↔
      ∃ (K : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (_ : supportedKernel f T K)
        (a : A ⟶ K) (b : K ⟶ A'), a ≫ b = φ :=
  FourierMukai.DirectImageLocalization.toSupportedQuotient_map_eq_zero_iff f φ

/-- **Remark 4.2 (1)**, by
`FourierMukai.DirectImageLocalization.quotientInclusionCompQuotientPushIso`. -/
theorem rem_pointwise_setup_quotients (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {T' T : Set (Pts X)} (hT' : IsClosed T') (hT : IsClosed T) (h : T' ⊆ T) :
    ∃ (Ψ : SupportedQuotient f T' ⥤ SupportedQuotient f T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient f T' ⋙ Ψ ≅
        supportedInclusion (Set.preimage_mono h) ⋙ toSupportedQuotient f T) ∧
      Nonempty (Ψ ⋙ quotientPush f hX hf hT ≅ quotientPush f hX hf hT' ⋙ supportedInclusion h) :=
  ⟨quotientInclusion f h, inferInstance, inferInstance, ⟨quotientInclusionIso f h⟩,
    ⟨quotientInclusionCompQuotientPushIso f hX hf hT' hT h⟩⟩

/-- **Remark 4.2 (2)**, by `FourierMukai.DirectImageLocalization.push_map_pull_map_eq_zero`. -/
theorem rem_pointwise_setup_base_change_morphisms {X' : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {g : X' ⟶ X} (hf : IsProperHom f) (hg : IsFlatHom g) {E E' : D B S hS Y}
    (hE : Dqc Y E) {α : E ⟶ E'} (hα : (push f).map α = 0) :
    (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map α) = 0 :=
  FourierMukai.DirectImageLocalization.push_map_pull_map_eq_zero hf hg hE hα

/-- **Remark 4.2 (2)**, by `FourierMukai.DirectImageLocalization.supportedPushCompSupportedPullIso`
and `FourierMukai.DirectImageLocalization.supportedKernel_le_inverseImage`. -/
theorem rem_pointwise_setup_base_change {X' : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {g : X' ⟶ X} (hX : IsNoetherianSpace X) (hX' : IsNoetherianSpace X') (hf : IsProperHom f)
    (hg : IsFlatHom g) {T : Set (Pts X)} (hT : IsClosed T) :
    ∃ (hp : IsProperHom (pullback.snd f g)) (hq : IsFlatHom (pullback.fst f g))
      (hs : ptsMap (pullback.fst f g) ⁻¹' (ptsMap f ⁻¹' T) =
        ptsMap (pullback.snd f g) ⁻¹' (ptsMap g ⁻¹' T)),
      Nonempty (supportedPush f hX hf hT ⋙ supportedPull g hg subset_rfl ≅
        supportedPull (pullback.fst f g) hq hs.subset ⋙ supportedPush (pullback.snd f g) hX' hp
          (hT.preimage (continuous_pointsMap B S hS g.hom))) ∧
      supportedKernel f T ≤ (supportedKernel (pullback.snd f g) (ptsMap g ⁻¹' T)).inverseImage
        (supportedPull (pullback.fst f g) hq hs.subset) :=
  ⟨FourierMukai.BaseChange.isProperHom_snd hf, isFlatHom_fst hg, preimage_ptsMap_fst_eq f g T,
    ⟨supportedPushCompSupportedPullIso hX hX' hf hg hT⟩, supportedKernel_le_inverseImage hf hg T⟩

/-- **Reminder 4.3**, by `FourierMukai.AlgebraicSpace.isNoetherianSpace_of_isOpenImmersion`. -/
theorem remind_pointwise_etale_noetherian {U : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) :
    IsNoetherianSpace U :=
  FourierMukai.AlgebraicSpace.isNoetherianSpace_of_isOpenImmersion hX j hj

variable {W V : AlgebraicSpaces B S hS} {j : V ⟶ W} {U : Subfunctor W.1}

/-- **Reminder 4.4 (1)**, by `FourierMukai.DirectImageLocalization.mem_range_or_mem_range`. -/
theorem remind_pointwise_ed_square_covering
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom) (x : Pts W) :
    x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) ∨ x ∈ Set.range (ptsMap j) :=
  FourierMukai.DirectImageLocalization.mem_range_or_mem_range hsq x

/-- **Reminder 4.4 (2)**, by
`FourierMukai.DirectImageLocalization.isElementaryDistinguishedSquare_pullback_fst`. -/
theorem remind_pointwise_ed_square_base_change
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    {W' : AlgebraicSpaces B S hS} (h : W' ⟶ W) :
    IsElementaryDistinguishedSquare B S hS W'.2 (U.preimage h.hom) (pullback.fst h j).hom :=
  FourierMukai.DirectImageLocalization.isElementaryDistinguishedSquare_pullback_fst hsq h

/-- **Reminder 4.4 (2)**, by `FourierMukai.DirectImageLocalization.edsComplementPoints_preimage`. -/
theorem remind_pointwise_ed_square_base_change_complement {W' : AlgebraicSpaces B S hS} (h : W' ⟶ W)
    (U : Subfunctor W.1) :
    edsComplementPoints B S hS (U.preimage h.hom) = ptsMap h ⁻¹' edsComplementPoints B S hS U :=
  FourierMukai.DirectImageLocalization.edsComplementPoints_preimage h U

/-- **Reminder 4.4 (3)**, by
`FourierMukai.DirectImageLocalization.isElementaryDistinguishedSquare_of_isOpenImmersion`. -/
theorem remind_pointwise_ed_square_open (hU : IsOpenSubspace B S hS U)
    (hj : IsOpenImmersion B S hS j.hom)
    (h : Set.range (pointsMap B S hS U.toFunctor U.ι) ∪ Set.range (ptsMap j) = Set.univ) :
    IsElementaryDistinguishedSquare B S hS W.2 U j.hom :=
  FourierMukai.DirectImageLocalization.isElementaryDistinguishedSquare_of_isOpenImmersion hU hj
    h

/-- **Lemma 4.5**, by
`FourierMukai.DirectImageLocalization.exists_comp_eq_of_push_map_eq_zero_of_dbCohSupported`. -/
theorem lem_phantom_criterion_composites {f : Y ⟶ X} {T : Set (Pts X)}
    (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (hT : IsClosed T)
    {E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : E ⟶ F)
    (hα : (push f).map α.hom = 0) :
    ∃ (K : _) (a : E ⟶ K) (b : K ⟶ F),
      a ≫ b = α ∧ (push f).map a.hom = 0 ∧ (push f).map b.hom = 0 :=
  FourierMukai.DirectImageLocalization.exists_comp_eq_of_push_map_eq_zero_of_dbCohSupported hX
    hf h hT α hα

/-- **Lemma 4.5**, by `FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_iff`. -/
theorem lem_phantom_criterion {f : Y ⟶ X} {T : Set (Pts X)}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (hT : IsClosed T) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful ↔
      ∀ (E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (α : E ⟶ F),
        (push f).map α.hom = 0 →
          ∃ (K : _) (_ : supportedKernel f T K) (a : E ⟶ K) (b : K ⟶ F), a ≫ b = α :=
  FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_iff hX hf h hT

/-- **Lemma 4.6**, by
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_isRegularLocalRing`. -/
theorem lem_regular_base {V : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsRegularLocalRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    {p : V ⟶ Affine.space U} (hU : IsNoetherianSpace (Affine.space U)) (hp : IsProperHom p)
    (h : IsStructureUnitIso p) {T : Set (Pts (Affine.space U))} (hT : IsClosed T) :
    (quotientPush p hU hp hT).IsEquivalence :=
  FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_isRegularLocalRing hU hp h
    hT

/-- **Lemma 4.7 (1)**, by
`FourierMukai.DirectImageLocalization.bijective_pull_map_of_supp_subset_source`. -/
theorem lem_excision_hom_source
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom) {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) (A : D B S hS W) :
    Function.Bijective fun φ : E ⟶ A ↦ (pull j).map φ :=
  FourierMukai.DirectImageLocalization.bijective_pull_map_of_supp_subset_source hsq hE A

/-- **Lemma 4.7 (1)**, by
`FourierMukai.DirectImageLocalization.bijective_pull_map_of_supp_subset_target`. -/
theorem lem_excision_hom_target
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom) {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) (A : D B S hS W) :
    Function.Bijective fun φ : A ⟶ E ↦ (pull j).map φ :=
  FourierMukai.DirectImageLocalization.bijective_pull_map_of_supp_subset_target hsq hE A

/-- **Lemma 4.7 (2)**, by `FourierMukai.DirectImageLocalization.excisionEquivalence`. -/
theorem lem_excision_equivalence
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V) {Z : Set (Pts W)} (hZ : IsClosed Z)
    (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ∃ e : (DbCohSupported W Z).FullSubcategory ≌ (DbCohSupported V
    (ptsMap j ⁻¹' Z)).FullSubcategory,
      Nonempty (e.functor ≅ supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale) subset_rfl) ∧
      Nonempty (e.inverse ⋙ (DbCohSupported W Z).ι ≅
        (DbCohSupported V (ptsMap j ⁻¹' Z)).ι ⋙ push j) :=
  ⟨excisionEquivalence hsq hW hV hZ hZT, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

/-- **Lemma 4.7 (3)**, by `FourierMukai.DirectImageLocalization.isEquivalence_quotientPull` and
`FourierMukai.DirectImageLocalization.quotientPushCompSupportedPullIso`. -/
theorem lem_excision_source_equivalences
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    {f : Y ⟶ W} (hf : IsProperHom f) (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ∃ (hp : IsProperHom (pullback.snd f j)) (hq : IsFlatHom (pullback.fst f j))
      (hs : ptsMap (pullback.fst f j) ⁻¹' (ptsMap f ⁻¹' Z) =
        ptsMap (pullback.snd f j) ⁻¹' (ptsMap j ⁻¹' Z)),
      (supportedPull (pullback.fst f j) hq hs.subset).IsEquivalence ∧
      supportedKernel f Z = (supportedKernel (pullback.snd f j) (ptsMap j ⁻¹' Z)).inverseImage
        (supportedPull (pullback.fst f j) hq hs.subset) ∧
      ∃ Ψ : SupportedQuotient f Z ⥤ SupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' Z),
        Ψ.IsEquivalence ∧
        Nonempty (toSupportedQuotient f Z ⋙ Ψ ≅ supportedPull (pullback.fst f j) hq hs.subset ⋙
          toSupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' Z)) ∧
        Nonempty (quotientPush f hW hf hZ ⋙
            supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale) subset_rfl ≅
          Ψ ⋙ quotientPush (pullback.snd f j) hV hp
            (hZ.preimage (continuous_pointsMap B S hS j.hom))) :=
  have hj := isFlat_of_isEtale B S hS hsq.isEtale
  ⟨FourierMukai.BaseChange.isProperHom_snd hf, isFlatHom_fst hj, preimage_ptsMap_fst_eq f j Z,
    isEquivalence_supportedPull_pullback_fst hsq hf hW hV hZ hZT,
    supportedKernel_eq_inverseImage hsq hf hW hV hZ hZT, quotientPull hf hj Z,
    isEquivalence_quotientPull hsq hf hW hV hZ hZT, ⟨quotientPullIso hf hj Z⟩,
    ⟨quotientPushCompSupportedPullIso hW hV hf hj hZ⟩⟩

/-- **Lemma 4.7 (3)**, by
`FourierMukai.DirectImageLocalization.quotientPush_iff_quotientPush_pullback_snd`. -/
theorem lem_excision_source
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)
    {f : Y ⟶ W} (hf : IsProperHom f) (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ∃ hp : IsProperHom (pullback.snd f j),
      let Φ := quotientPush f hW hf hZ
      let Φ' := quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))
      (Φ.Full ↔ Φ'.Full) ∧ (Φ.Faithful ↔ Φ'.Faithful) ∧ (Φ.EssSurj ↔ Φ'.EssSurj) ∧
        (Φ.HasRetractDenseImage ↔ Φ'.HasRetractDenseImage) :=
  ⟨_, quotientPush_iff_quotientPush_pullback_snd hsq hf hW hV hZ hZT⟩

/-- **Lemma 4.8**, by
`FourierMukai.DirectImageLocalization.isEquivalence_liftVerdierQuotient_supportedPull`. -/
theorem lem_spaces_base_quotient (hW : IsNoetherianSpace W) (i : V ⟶ W)
    (hi : IsOpenImmersion B S hS i.hom) {Z : Set (Pts W)} (hZ : IsClosed Z) :
    let K := (DbCohSupported W (Z ∩ (Set.range (ptsMap i))ᶜ)).inverseImage (DbCohSupported W Z).ι
    ∃ Ψ : K.trW.Localization ⥤ (DbCohSupported V (ptsMap i ⁻¹' Z)).FullSubcategory,
      Ψ.IsEquivalence ∧ Nonempty (K.trW.Q ⋙ Ψ ≅ supportedPull i
        (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hi)) subset_rfl) :=
  ⟨_, isEquivalence_liftVerdierQuotient_supportedPull hW i hi hZ,
    ⟨Functor.liftVerdierQuotientIso _ _ _⟩⟩

section SmallerSupport

variable {V : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  {j : Affine.space V ⟶ X} {U : Subfunctor X.1} {f : Y ⟶ X} {T' Z : Set (Pts X)}

/-- **Remark 4.10**, by
`FourierMukai.DirectImageLocalization.isNoetherianRing_and_isProperHom_pullback_snd`. -/
theorem rem_pointwise_square
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) ∧
      (IsNoetherianSpace (Affine.space V) ∧ IsProperHom (pullback.snd f j) ∧
        IsStructureUnitIso (pullback.snd f j)) ∧
      ∀ {T' : Set (Pts X)}, IsClosed T' → T' ⊆ edsComplementPoints B S hS U →
        (supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale)
          (subset_refl (ptsMap j ⁻¹' T'))).IsEquivalence ∧
        ∃ (hq : IsFlatHom (pullback.fst f j))
          (hs : ptsMap (pullback.fst f j) ⁻¹' (ptsMap f ⁻¹' T') =
            ptsMap (pullback.snd f j) ⁻¹' (ptsMap j ⁻¹' T')),
          (supportedPull (pullback.fst f j) hq hs.subset).IsEquivalence ∧
          ∃ Ψ : SupportedQuotient f T' ⥤ SupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' T'),
            Ψ.IsEquivalence ∧
            Nonempty (toSupportedQuotient f T' ⋙ Ψ ≅
              supportedPull (pullback.fst f j) hq hs.subset ⋙
                toSupportedQuotient (pullback.snd f j) (ptsMap j ⁻¹' T')) :=
  have hj := isFlat_of_isEtale B S hS hsq.isEtale
  have H := isNoetherianRing_and_isProperHom_pullback_snd hsq hX hf h
  ⟨H.1, H.2.1, fun hT' hT'U ↦ ⟨(H.2.2 hT' hT'U).1, isFlatHom_fst hj, preimage_ptsMap_fst_eq f j _,
    (H.2.2 hT' hT'U).2.1, quotientPull hf hj _, (H.2.2 hT' hT'U).2.2,
    ⟨quotientPullIso hf hj _⟩⟩⟩

/-- **Lemma 4.12 (1)**, by `FourierMukai.DirectImageLocalization.exists_supportedKernel_fac`. -/
theorem lem_cross_factor (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U) {A K : D B S hS Y}
    (hA : DbCohSupported Y (ptsMap f ⁻¹' T') A) (hK : DbCoh Y K) (hK' : IsZero ((push f).obj K))
    (φ : A ⟶ K) :
    ∃ (E : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (_ : supportedKernel f T' E)
      (a : A ⟶ E.obj) (b : E.obj ⟶ K), a ≫ b = φ :=
  FourierMukai.DirectImageLocalization.exists_supportedKernel_fac hsq hX hf hT' hT'U hA hK hK' φ

/-- **Lemma 4.12 (2)**, by
`FourierMukai.DirectImageLocalization.exists_trW_supportedKernel_map_comp_eq`. -/
theorem lem_cross_roof (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U)
    (h : T' ⊆ Z)
    (A : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
    (D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (w : (toSupportedQuotient f Z).obj ((supportedInclusion (Set.preimage_mono h)).obj A) ⟶
      (toSupportedQuotient f Z).obj D) :
    ∃ (A' : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (σ : A' ⟶ A)
      (v : (supportedInclusion (Set.preimage_mono h)).obj A' ⟶ D), (supportedKernel f T').trW σ ∧
        (toSupportedQuotient f Z).map ((supportedInclusion (Set.preimage_mono h)).map σ) ≫ w =
          (toSupportedQuotient f Z).map v :=
  FourierMukai.DirectImageLocalization.exists_trW_supportedKernel_map_comp_eq hsq hX hf hT' hT'U
    h A D w

/-- **Lemma 4.12 (3)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientInclusion`. -/
theorem lem_cross_ff (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U) (h : T' ⊆ Z) :
    ∃ (Ψ : SupportedQuotient f T' ⥤ SupportedQuotient f Z) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient f T' ⋙ Ψ ≅
        supportedInclusion (Set.preimage_mono h) ⋙ toSupportedQuotient f Z) ∧
      Ψ.Full ∧ Ψ.Faithful :=
  ⟨quotientInclusion f h, inferInstance, inferInstance, ⟨quotientInclusionIso f h⟩,
    full_and_faithful_quotientInclusion hsq hX hf hT' hT'U h⟩

/-- **Lemma 4.12 (4)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_subset`. -/
theorem lem_cross_restrict (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U)
    (hZ : IsClosed Z) (h : T' ⊆ Z) (hV : IsNoetherianSpace (Affine.space V))
    (hp : IsProperHom (pullback.snd f j))
    (H : (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Faithful) :
    ((quotientPush (pullback.snd f j) hV hp
        (hT'.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV hp
        (hT'.preimage (continuous_pointsMap B S hS j.hom))).Faithful) ∧
      (quotientPush f hX hf hT').Full ∧ (quotientPush f hX hf hT').Faithful :=
  full_and_faithful_quotientPush_of_subset hsq hX hf hT' hT'U hZ h hV H

/-- **Lemma 4.12 (5)**, by `FourierMukai.DirectImageLocalization.bijective_quotientPush_map`. -/
theorem lem_cross_bij (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hT' : IsClosed T')
    (hT'U : T' ⊆ edsComplementPoints B S hS U)
    (hZ : IsClosed Z) (h : T' ⊆ Z)
    [(quotientPush f hX hf hT').Full]
    (A D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (hAD : supp Y A.obj ⊆ ptsMap f ⁻¹' T' ∨ supp Y D.obj ⊆ ptsMap f ⁻¹' T') :
    Function.Bijective ((quotientPush f hX hf hZ).map :
      ((toSupportedQuotient f Z).obj A ⟶ (toSupportedQuotient f Z).obj D) → _) :=
  FourierMukai.DirectImageLocalization.bijective_quotientPush_map hsq hX hf hT' hT'U hZ h A D
    hAD

end SmallerSupport

/-- **Theorem 4.13**, by
`DirectImageLocalization.full_and_faithful_quotientPush_of_forall_quotientPushLocal`. -/
theorem thm_affine_pointwise {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    {f : Y ⟶ Affine.space U} (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {T : Set (Pts (Affine.space U))} (hT : IsClosed T)
    (H : ∀ x : (BigFppfOver.toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ∀ (hx : IsNoetherianSpace (Affine.space (stalkObject U x)))
        (hp : IsProperHom (pullback.snd f (stalkHom U x)))
        (hc : IsClosed ({stalkClosedPoint x} : Set (Pts (Affine.space (stalkObject U x))))),
        (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Full ∧
          (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Faithful) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful :=
  full_and_faithful_quotientPush_of_forall_quotientPushLocal hX hf h hT fun x hx ↦ H x hx _ _ _

/-- **Theorem 4.14**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_square`. -/
theorem thm_ed_gluing {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {j : Affine.space V ⟶ X} {U : Subfunctor X.1}
    {f : Y ⟶ X} (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f) {Z : Set (Pts X)}
    (hZ : IsClosed Z) (hU : IsNoetherianSpace (edsOpen B S hS hsq))
    (hV : IsNoetherianSpace (Affine.space V))
    (hq : IsProperHom (pullback.snd f (edsOpenHom B S hS hsq)))
    (hp : IsProperHom (pullback.snd f j))
    (HU : (quotientPush (pullback.snd f (edsOpenHom B S hS hsq)) hU hq
        (hZ.preimage (continuous_pointsMap B S hS (edsOpenHom B S hS hsq).hom))).Full)
    (HV : (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV hp
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Faithful) :
    (quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful :=
  full_and_faithful_quotientPush_of_square hsq hX hf h hZ hU hV HU HV

/-- **Theorem 4.15**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_isEtale`. -/
theorem thm_spaces_induction {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) → IsEtale B S hS a.hom →
      ∀ (hW : IsNoetherianSpace (Affine.space W)) (hp : IsProperHom (pullback.snd f a)),
        (quotientPush (pullback.snd f a) hW hp
          (hZ.preimage (continuous_pointsMap B S hS a.hom))).Full ∧
        (quotientPush (pullback.snd f a) hW hp
          (hZ.preimage (continuous_pointsMap B S hS a.hom))).Faithful) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_forall_isEtale hX hf h hZ fun W a hW ha hN ↦ H W a hW ha hN _

/-- **Theorem 4.16 (1)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_isEtale_stalk`. -/
theorem thm_pointwise_etale {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (H : ∀ (W : BigFppfOver B S hS) (a : Affine.space W ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) → IsEtale B S hS a.hom →
      ∀ w : (BigFppfOver.toScheme B S hS).obj W,
        ptsMap a ((pointsEquivScheme B S hS W).symm w) ∈ Z →
        ¬ IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj W).presheaf.stalk w) →
      ∀ (hw : IsNoetherianSpace (Affine.space (stalkObject W w)))
        (hp : IsProperHom (pullback.snd f (stalkHom W w ≫ a)))
        (hc : IsClosed ({stalkClosedPoint w} : Set (Pts (Affine.space (stalkObject W w))))),
        (quotientPush (pullback.snd f (stalkHom W w ≫ a)) hw hp hc).Full ∧
          (quotientPush (pullback.snd f (stalkHom W w ≫ a)) hw hp hc).Faithful) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ x ∈ Z, HasFibreIndexOne f x) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_forall_isEtale_stalk hX hf h hZ fun W a hW ha w hw hr hN ↦
    H W a hW ha w hw hr hN _ _

/-- **Theorem 4.16 (2)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_stalk`. -/
theorem thm_pointwise_zariski {U : BigFppfOver B S hS}
    {f : Y ⟶ Affine.space U} (hX : IsNoetherianSpace (Affine.space U)) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {T : Set (Pts (Affine.space U))} (hT : IsClosed T)
    (H : ∀ x : (BigFppfOver.toScheme B S hS).obj U, (pointsEquivScheme B S hS U).symm x ∈ T →
      ¬ IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk x) →
      ∀ (hx : IsNoetherianSpace (Affine.space (stalkObject U x)))
        (hp : IsProperHom (pullback.snd f (stalkHom U x)))
        (hc : IsClosed ({stalkClosedPoint x} : Set (Pts (Affine.space (stalkObject U x))))),
        (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Full ∧
          (quotientPush (pullback.snd f (stalkHom U x)) hx hp hc).Faithful) :
    ((quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful ∧
      (quotientPush f hX hf hT).HasRetractDenseImage) ∧
      ((∀ x ∈ T, HasFibreIndexOne f x) → (quotientPush f hX hf hT).IsEquivalence) :=
  full_and_faithful_quotientPush_of_forall_stalk hX hf h hT fun x hx hr ↦ H x hx hr _ _ _

end Pointwise

end

end

end Lan26m
