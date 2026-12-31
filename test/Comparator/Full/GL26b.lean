/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import SchemeTheory.Varieties.Geometrically.Regular
import Preliminaries.Categories.Monoidal.InvertibleObject
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Invertible
import TopicsForDerivedCategoriesInGeometry.Duality.DualizingComplex
import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural
import TopicsForDerivedCategoriesInGeometry.Duality.Gorenstein
import TopicsForDerivedCategoriesInGeometry.Duality.ShriekOfRightAdjoint
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.DualizingComplexIso
import SchemeTheory.Varieties.SmoothGeometricallyRegular
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Gorenstein
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.KernelSmooth
import TopicsForDerivedCategoriesInGeometry.Perfectness.Fibres
import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
import TopicsForDerivedCategoriesInGeometry.Perfectness.RegularCriterion

/-!
# The solution of the third-tier comparator for [GL26b]

Each statement of `preprints/Full/GL26b.lean`, proved from the library's tagged theorem: the
solution module of `comparator/Full/GL26b.json`.  The statements with an arbitrary right adjoint of
$\mathbf{R}p_*$ follow by the uniqueness of right adjoints.
-/

namespace GL26b

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space
open DCAG DCAG.AlgebraicSpace DCAG.Invariance
open DCAG.Duality DCAG.Examples DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
  DerivedCategory.instAdditiveShiftFunctorInt

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The introduction -/

section Partners

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Theorem 1.1**, by `DCAG.Invariance.isSmoothHom_tfae_perf`. -/
theorem thm_smoothness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    List.TFAE [IsSmoothHom f₁, IsSmoothHom f₂, Perf _ E] :=
  isSmoothHom_tfae_perf hS' hf₁ hfl₁ hf₂ hfl₂ hE

/-- **Theorem 1.3**, by `DCAG.Invariance.isGorenstein_iff_of_isEquivalenceOn`. -/
theorem thm_gorensteinness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    Space.IsGorenstein B S hS f₁.hom ↔ Space.IsGorenstein B S hS f₂.hom :=
  isGorenstein_iff_of_isEquivalenceOn hS' hf₁ hfl₁ hf₂ hfl₂ hE.dbCoh hE.isEquivalenceOn

end Partners

/-- **Example 1.2**, geometric regularity, by
`AlgebraicGeometry.smooth_iff_isGeometricallyRegular`. -/
theorem ex_nonperfect_kernels_are_needed_geometrically_regular {k : Type u} [Field k]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ IsGeometricallyRegular f :=
  smooth_iff_isGeometricallyRegular f

/-- **Example 1.2**, the kernel of the identity functor, by
`DCAG.Examples.nonempty_transformOver_diagKernel_overFieldHom_iso`. -/
theorem ex_nonperfect_kernels_are_needed_identity_functor {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :
    Nonempty ((Dqc _).ι ⋙ transformOver (overFieldHom hS hk σ f) (overFieldHom hS hk σ f)
        (diagKernel (overFieldHom hS hk σ f)) ≅ (Dqc _).ι) :=
  nonempty_transformOver_diagKernel_overFieldHom_iso hk σ f

/-- **Example 1.2**, the claim for every scheme, by
`DCAG.Examples.not_perf_of_not_smooth`. -/
theorem ex_nonperfect_kernels_are_needed_not_perfect {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (hf : ¬ Smooth f) :
    (∀ E, IsFourierMukaiKernel (overFieldHom hS hk σ f) (overFieldHom hS hk σ f) E → ¬ Perf _ E) ∧
      ¬ Perf _ (IntegralTransform.diagKernel (overFieldHom hS hk σ f)) :=
  not_perf_of_not_smooth hk σ f hf

/-- **Example 1.2**, the curve, by
`DCAG.Examples.isRegularSpace_and_not_isSmoothHom_and_not_perf`. -/
theorem ex_nonperfect_kernels_are_needed_plane_cubic
    (hk : B.Contains (Spec (.of RatFuncThree.{u}))) (σ : Spec (.of RatFuncThree.{u}) ⟶ S) :
    ∃ _ : IsProper (negPlaneCubicHom RatFuncThree.t.{u}),
      IsProperHom (overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)) ∧
      IsRegularSpace (AlgebraicGeometry.yonedaSpace B S hS
        (overFieldObject hS hk σ (negPlaneCubicHom RatFuncThree.t))) ∧
      ¬ IsSmoothHom (overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)) :=
  have h := isRegularSpace_and_not_isSmoothHom_and_not_perf (hS := hS) σ
  ⟨inferInstance, h.1, h.2.1, h.2.2.1⟩

/-! ### Sections 2 and 3 -/

/-- **Example 2.1**, by
`DCAG.Perfectness.triangEnvelope_structureObj_eq_dbCoh_yonedaSpace`. -/
theorem ex_regular_ring (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] :
    (ObjectProperty.singleton (IntegralTransform.structureObj
      (AlgebraicGeometry.yonedaSpace B S hS T))).triangEnvelope =
      DbCoh (AlgebraicGeometry.yonedaSpace B S hS T) :=
  Perfectness.triangEnvelope_structureObj_eq_dbCoh_yonedaSpace T

/-- **Lemma 3.1**, by `DCAG.AlgebraicSpace.isInvertible_iff_exists_isInvertible_pull`. -/
theorem lem_invertible_via_etale_presentation {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS X) :
    @IsInvertible _ _ (Mates.monoidalD X) E ↔
      ∃ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X),
        IsFinitePresentation B S hS s.hom ∧ IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
          @IsInvertible _ _ (Mates.monoidalD (yonedaSpace B S hS U)) ((pull s).obj E) :=
  isInvertible_iff_exists_isInvertible_pull hXqc hXqs E

/-- **Lemma 3.2**, by
`DCAG.Duality.nonempty_upperShriek_iso_pullQc_of_isEtale`. -/
theorem lem_upper_shriek_equals_pullback_for_etale {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) (hsep : IsSeparated B S hS f.hom)
    (het : IsEtale B S hS f.hom) (c : DCAG.Duality.Compactification f)
    (hqc : IsQuasiCompact B S hS c.p.hom)
    (hqs : IsQuasiSeparated B S hS c.p.hom)
    (R : (Dqc X).FullSubcategory ⥤ (Dqc c.space).FullSubcategory)
    (adj : pushQc c.p hqc hqs ⊣ R) :
    Nonempty (R ⋙ pullQc c.j ≅ pullQc f) :=
  (nonempty_upperShriek_iso_pullQc_of_isEtale hY hX hsep het c).map fun e ↦
    rightAdjointCompPullQcIso c hX adj ≪≫ e

/-- **Lemma 3.3**, by
`DCAG.Duality.isDualizingComplexOnSpace_upperShriek_obj`. -/
theorem lem_pullback_dualizing_complex {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) (hsep : IsSeparated B S hS f.hom)
    (hft : IsFiniteTypeHom f) (c : DCAG.Duality.Compactification f)
    (hqc : IsQuasiCompact B S hS c.p.hom)
    (hqs : IsQuasiSeparated B S hS c.p.hom)
    (R : (Dqc X).FullSubcategory ⥤ (Dqc c.space).FullSubcategory)
    (adj : pushQc c.p hqc hqs ⊣ R) (K : (Dqc X).FullSubcategory)
    (hK : IsDualizingComplexOnSpace B S hS X.1 X.2 hX.2.2 K) :
    IsDualizingComplexOnSpace B S hS Y.1 Y.2 hY.2.2 ((R ⋙ pullQc c.j).obj K) :=
  .of_iso ((rightAdjointCompPullQcIso c hX adj).app K).symm
    (isDualizingComplexOnSpace_upperShriek_obj hY hX hsep hft c K hK)

/-! ### Section 4 -/

/-- **Lemma 4.3**, by
`DCAG.Duality.isGorenstein_iff_isInvertible_upperShriek_structureQcObj`. -/
theorem lem_Gorenstein_morphism_iff_invertible {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hfl : IsFlatHom f)
    (R : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory)
    (adj : pushQc f hf.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf.1) ⊣ R) :
    Space.IsGorenstein B S hS f.hom ↔
      @IsInvertible _ _ (Mates.monoidalD Y) (R.obj (structureQcObj X)).obj := by
  let _ := Mates.monoidalD Y
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hn := BaseChange.isNoethSepFpHom_of_isProperHom hY hX hf
  let c := Compactification.ofIsProper f hf
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom hn hf c
  let i := (Dqc Y).ι.mapIso
    ((adj.rightAdjointUniq (upperTimesAdj f hn.isQcqsHom) ≪≫ e).app (structureQcObj X))
  rw [isGorenstein_iff_isInvertible_upperShriek_structureQcObj hX hf hfl c]
  exact ⟨isInvertible_of_iso i.symm, isInvertible_of_iso i⟩

/-- **Lemma 4.4**, by `DCAG.Duality.nonempty_serreFunctor_iff_isGorenstein`. -/
theorem lem_Gorenstein_iff_serre_functor_relative {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (SerreFunctor f) ↔ Space.IsGorenstein B S hS f.hom :=
  nonempty_serreFunctor_iff_isGorenstein hX hf hfl

section Partners

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Lemma 4.5 (1)**, by `DCAG.Invariance.pushSheafHomTransformIso`. -/
theorem lem_Gorenstein_alt_proof1_push (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K) :
    Nonempty ((Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ pushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K)) :=
  ⟨pushSheafHomTransformIso hS' hf₁ hf₂ hK.dbCoh hK.isEquivalenceOn⟩

/-- **Lemma 4.5 (2)**, by `DCAG.Invariance.dualPushSheafHomTransformIso`. -/
theorem lem_Gorenstein_alt_proof1_dual (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K) :
    Nonempty ((Perf Y₁).ι.op ⋙ dualPushSheafHom f₁ ⋙
        (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ dualPushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K)) :=
  ⟨dualPushSheafHomTransformIso hS' hf₁ hf₂ hK.dbCoh hK.isEquivalenceOn⟩

/-- **Lemma 4.6**, by `DCAG.Invariance.pushSheafHomSerreIso`, from which
`DCAG.Invariance.pushSheafHomSerreTransformIso` is formed. -/
theorem lem_Gorenstein_alt_proof2 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K)
    (hqc : IsQuasiCompact B S hS (Limits.pullback.snd f₁ f₂).hom)
    (hqs : IsQuasiSeparated B S hS (Limits.pullback.snd f₁ f₂).hom)
    (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (adj : pushQc (Limits.pullback.snd f₁ f₂) hqc hqs ⊣ R)
    (Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (adjQ : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) (𝕊₁ : SerreFunctor f₁) :
    ∃ (hΦ : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P))
      (hΨ : ∀ P, Perf Y₂ P → Perf Y₁ ((spanTransform (Limits.pullback.snd f₁ f₂)
        (Limits.pullback.fst f₁ f₂)
        ((qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).obj (R.obj (structureQcObj Y₂))).obj).obj P)),
      Nonempty ((Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙
          (Functor.whiskeringLeft _ _ _).obj (𝕊₁.equivalence.functor ⋙ (Perf Y₁).ι) ≅
        (perfTransform f₁ f₂ hΦ).op ⋙ ((Perf Y₂).ι.op ⋙ pushSheafHom f₂ ⋙
          (Functor.whiskeringLeft _ _ _).obj
            ((((Perf Y₁).lift ((Perf Y₂).ι ⋙ spanTransform (Limits.pullback.snd f₁ f₂)
                (Limits.pullback.fst f₁ f₂)
                ((qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).obj (R.obj (structureQcObj Y₂))).obj)
                fun P ↦ hΨ P.obj P.property) ⋙
              𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hΦ) ⋙ (Perf Y₂).ι)) ⋙
          (Functor.whiskeringLeft _ _ _).obj (perfTransform f₁ f₂ hΦ)) := by
  have hE := isEquivalenceOn_dqc_and_perf f₁ f₂ hS' hf₁ hf₂ hK.dbCoh hK.isEquivalenceOn
  let j := (qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).mapIso
    ((adj.rightAdjointUniq (upperTimesAdj _
      (BaseChange.isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂))).app (structureQcObj Y₂))
  let w : spanTransform (Limits.pullback.snd f₁ f₂) (Limits.pullback.fst f₁ f₂) _ ≅
      spanTransform (Limits.pullback.snd f₁ f₂) (Limits.pullback.fst f₁ f₂) _ :=
    Functor.isoWhiskerLeft (pull _)
      (Functor.isoWhiskerRight ((DCAG.AlgebraicSpace.tensor _).flip.mapIso
        ((Dqc _).ι.mapIso j)) (push _))
  have hΨ : ∀ P, Perf Y₂ P → Perf Y₁ ((spanTransform (Limits.pullback.snd f₁ f₂)
      (Limits.pullback.fst f₁ f₂)
      ((qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).obj (R.obj (structureQcObj Y₂))).obj).obj P) := fun P hP ↦
    have := perfectProperty_isClosedUnderIsomorphisms Y₁
    (Perf Y₁).prop_of_iso (w.app P).symm (perf_rightAdjointDqcTransform hS' hf₁ hf₂ hK.dbCoh
      hK.isEquivalenceOn adjQ P hP)
  obtain ⟨e⟩ := nonempty_perfTransform_comp_rightAdjoint_iso hS' hf₁ hf₂ hK.dbCoh
    hK.isEquivalenceOn adjQ hE.2.2.choose
  let v : (Perf Y₁).lift ((Perf Y₂).ι ⋙ spanTransform (Limits.pullback.snd f₁ f₂)
        (Limits.pullback.fst f₁ f₂)
        ((qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).obj (R.obj (structureQcObj Y₂))).obj)
        (fun P ↦ hΨ P.obj P.property) ≅
      rightAdjointPerfTransform hS' hf₁ hf₂ hK.dbCoh hK.isEquivalenceOn adjQ :=
    NatIso.ofComponents (fun P ↦ ObjectProperty.isoMk _ (w.app P.obj))
      fun x ↦ ObjectProperty.hom_ext _ (w.hom.naturality x.hom)
  exact ⟨hE.2.2.choose, hΨ, ⟨pushSheafHomSerreIso f₁ f₂ hK.dbCoh.1.2
    (IntegralTransform.isQuasiCompact_of_isProper (BaseChange.isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (BaseChange.isProperHom_snd hf₁))
      hE.2.1.fullyFaithfulOn
    (IntegralTransform.isQuasiCompact_of_isProper hf₁)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁)
    (IntegralTransform.isQuasiCompact_of_isProper hf₂)
      (IntegralTransform.isQuasiSeparated_of_isProper hf₂) _ 𝕊₁
    (Functor.isoWhiskerLeft _ v ≪≫ e)⟩⟩

end Partners

/-! ### Section 5 -/

/-- **Lemma 5.6**, by `DCAG.Perfectness.isRegularSpace_iff_perf_eq_dbCoh`. -/
theorem lem_regular_iff_perfect_is_dbcoh {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) : IsRegularSpace X ↔ Perf X = DbCoh X :=
  Perfectness.isRegularSpace_iff_perf_eq_dbCoh hX

/-- **Lemma 5.9**, by `DCAG.Perfectness.perf_of_forall_perf_pull_fibre`. -/
theorem lem_perf_by_fibers_of_morphism {X Y : AlgebraicSpaces B S hS}
    (hY : IsNoetherianSpace Y) (f : Y ⟶ X) (hf : IsFinitePresentation B S hS f.hom)
    {E : D B S hS Y} (hE : DbCoh Y E)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      Perf (Limits.pullback f x.hom) ((pull (Limits.pullback.fst f x.hom)).obj E)) :
    Perf Y E :=
  Perfectness.perf_of_forall_perf_pull_fibre hY f hf hE h

section Partners

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Proposition 5.7**, by
`DCAG.Invariance.isSmoothHom_iff_of_isFourierMukaiKernel`. -/
theorem prop_smoothness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    IsSmoothHom f₁ ↔ IsSmoothHom f₂ :=
  isSmoothHom_iff_of_isFourierMukaiKernel hS' hf₁ hfl₁ hf₂ hfl₂ hE

/-- **Lemma 5.8**, by `DCAG.Invariance.not_perf_of_not_isRegularSpace`. -/
theorem lem_obstruction_to_singular_equivalence (hS' : IsNoetherianSpace S')
    (hreg : IsRegularSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K)
    (hY₁ : ¬ IsRegularSpace Y₁) : ¬ Perf _ K :=
  not_perf_of_not_isRegularSpace hS' hreg hf₁ hfl₁ hf₂ hK hY₁

/-- **Proposition 5.10**, by `DCAG.Invariance.isSmoothHom_iff_perf`. -/
theorem prop_kernel_smoothness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    IsSmoothHom f₁ ↔ Perf _ E :=
  isSmoothHom_iff_perf hS' hf₁ hfl₁ hf₂ hfl₂ hE

end Partners

end

end GL26b
