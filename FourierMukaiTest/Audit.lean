/-
Copyright (c) 2026 Relative Fourier--Mukai formalization project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai
import FourierMukai.WeakApproximability.GluingNonVacuity
import FourierMukai.WeakApproximability.SmallModel
import FourierMukai.WeakApproximability.SumUniversePreferred

/-!
# Axiom audit

Run `lean FourierMukaiTest/Audit.lean` to print the axioms of the headline declarations.
None depends on `sorryAx`: the tree has no `sorry`.
-/

open RelativeFM

-- Proved (no `sorryAx` expected):
#print axioms RelativeFM.Trinatural.isIso_app_shift
#print axioms RelativeFM.Trinatural.isIso_app_zero
#print axioms RelativeFM.Trinatural.isIso_app_of_distinguished
#print axioms RelativeFM.Trinatural.isoLocus_isTriangulated
#print axioms RelativeFM.Trinatural.isoLocus_isClosedUnderIsomorphisms
-- Audit: the Type-valued `IsCompact` is uninhabited (`Prelim/CompactnessAudit.lean`):
#print axioms RelativeFM.not_isCompact_of_hasZeroObject
-- Non-vacuity of the additive compactness used by Lemmas 2.4 and 2.5:
#print axioms RelativeFM.isCompactAb_zero
-- One direction of Lemma 2.4 (`FourierMukai/CategoricalPreliminaries/CompactGeneration.lean`):
#print axioms RelativeFM.ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top
#print axioms RelativeFM.isPaperGenerator_of_isLocalizingGenerator
-- Neeman 1996, Theorem 5.1 (both directions), `Prelim/Neeman51.lean` (used by GL26 Lemma 5.11):
#print axioms RelativeFM.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
#print axioms RelativeFM.sumUniverse_isCompactAb_shift
#print axioms RelativeFM.Adjunction.bijective_postcomp_sigmaComparison
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_of_detects
#print axioms RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_of_isCompactAb
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_iff
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_iff_of_singlyCompactlyGenerated
#print axioms RelativeFM.Trinatural.id
#print axioms RelativeFM.Trinatural.comp
#print axioms RelativeFM.isIso_app_of_retract
#print axioms RelativeFM.Trinatural.isoLocus_isStableUnderRetracts
#print axioms RelativeFM.Trinatural.isIso_of_isClassicalGenerator
#print axioms RelativeFM.isIso_app_coproduct
#print axioms RelativeFM.Trinatural.isIso_app_coprod
#print axioms RelativeFM.mate_eq_mateEquiv
#print axioms RelativeFM.isIso_mate_iff
#print axioms RelativeFM.Adjunction.twist
#print axioms RelativeFM.Bicategorical.twist
#print axioms RelativeFM.unitsComparisonIso_spec
#print axioms RelativeFM.Adjunction.existsUnique_twist_eq
#print axioms RelativeFM.representablyFullyFaithful_iff
#print axioms RelativeFM.adjunction_isEquivalence_tfae
-- GL26 Definition 7.7 and Lemma 7.8, the double categories of adjunctions and the mate
-- isomorphism (`Prelim/MatesDouble.lean`):
#print axioms RelativeFM.lAdj
#print axioms RelativeFM.rAdj
#print axioms RelativeFM.lAdjIsoRAdj
#print axioms RelativeFM.mateEquiv_sqHComp
#print axioms RelativeFM.mateEquiv_id_square
#print axioms RelativeFM.mateEquiv_sqVComp
#print axioms RelativeFM.lAdjIsoRAdjCat
-- GL26 §7.2, Lemmas 7.12, 7.13, 7.15, 7.17 (`Prelim/BaseChangeMates.lean`):
#print axioms RelativeFM.BaseChangeMates.PullPushData.conjugateEquiv_lam
#print axioms RelativeFM.BaseChangeMates.PullPushData.thetaLeftMate_eq_theta
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_of_isIso_xi
#print axioms RelativeFM.BaseChangeMates.PullPushData.betaLeftMate_eq_beta
#print axioms RelativeFM.BaseChangeMates.PullPushData.rho_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.xi_vert_comp
#print axioms RelativeFM.BaseChangeMates.constPullPushData
#print axioms RelativeFM.BaseChangeMates.constPullPushData_isIso_theta
-- GL26 Remark 7.23 (`CategoricalPreliminaries/Mates/BaseChange.lean`, `…/Mates/AdjointTriple.lean`):
#print axioms RelativeFM.BaseChangeMates.PullPushData.tfae_conj
#print axioms RelativeFM.BaseChangeMates.PullPushData.unitSquare_pullComp
#print axioms RelativeFM.BaseChangeMates.PullPushData.counitSquare_pullComp
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.cross_assoc
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.cross_id_comp
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.cross_comp_id
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.dual
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.dual_theta
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.dual_xi
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.dual_beta
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.isIso_dual_theta_iff
#print axioms RelativeFM.BaseChangeMates.constAdjointTriple
-- GL26 Remark 7.23 (1), (2), the pseudofunctors into `Adj Cat` (`…/Mates/AdjPseudofunctor.lean`,
-- `ForMathlib/CategoryTheory/Bicategory/`):
#print axioms CategoryTheory.Bicategory.Adj.eqToHom_τl
#print axioms CategoryTheory.Bicategory.Adj.eqToHom_τr
#print axioms CategoryTheory.PrelaxFunctor.map₂_associator_hom_eq_eqToHom
#print axioms CategoryTheory.PrelaxFunctor.map₂_associator_inv_eq_eqToHom
#print axioms CategoryTheory.PrelaxFunctor.map₂_leftUnitor_hom_eq_eqToHom
#print axioms CategoryTheory.PrelaxFunctor.map₂_leftUnitor_inv_eq_eqToHom
#print axioms CategoryTheory.PrelaxFunctor.map₂_rightUnitor_hom_eq_eqToHom
#print axioms CategoryTheory.PrelaxFunctor.map₂_rightUnitor_inv_eq_eqToHom
#print axioms CategoryTheory.PrelaxFunctor.map₂_eq_eqToHom
#print axioms CategoryTheory.Pseudofunctor.mapComp_assoc_eq_eqToHom
#print axioms CategoryTheory.Pseudofunctor.mapComp_id_left_eq_eqToHom
#print axioms CategoryTheory.Pseudofunctor.mapComp_id_right_eq_eqToHom
#print axioms CategoryTheory.Pseudofunctor.pseudofunctorOfIsLocallyDiscrete_eq
#print axioms CategoryTheory.Pseudofunctor.mkPseudofunctor_eq
#print axioms RelativeFM.BaseChangeMates.PullPushData.toPseudofunctor
#print axioms RelativeFM.BaseChangeMates.PullPushData.ofPseudofunctor
#print axioms RelativeFM.BaseChangeMates.PullPushData.ofPseudofunctor_toPseudofunctor
#print axioms RelativeFM.BaseChangeMates.PullPushData.toPseudofunctor_ofPseudofunctor
#print axioms RelativeFM.BaseChangeMates.PullPushData.equivPseudofunctor
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.pushCrossPseudofunctor
-- Non-vacuity: the pseudofunctors of the constant adjoint pair and of the constant adjoint triple.
example (S : Type) [CategoryTheory.Category.{0} S] (C : Type) [CategoryTheory.Category.{0} C] :
    CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete Sᵒᵖ)
      (CategoryTheory.Bicategory.Adj CategoryTheory.Cat.{0, 0}) :=
  (RelativeFM.BaseChangeMates.constPullPushData S C).toPseudofunctor
example (S : Type) [CategoryTheory.Category.{0} S] (C : Type) [CategoryTheory.Category.{0} C] :
    CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete S)
      (CategoryTheory.Bicategory.Adj CategoryTheory.Cat.{0, 0}) :=
  (RelativeFM.BaseChangeMates.constAdjointTriple S C).pushCrossPseudofunctor
-- GL26 Remark 7.23 (3), existence and uniqueness (`…/Mates/AdjointTripleExtension.lean`):
#print axioms RelativeFM.BaseChangeMates.PullPushData.pull_assoc_of_push_assoc
#print axioms RelativeFM.BaseChangeMates.PullPushData.pull_id_comp_of_push_id_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.pull_comp_id_of_push_comp_id
#print axioms RelativeFM.BaseChangeMates.PullPushData.pushComp_eq
#print axioms RelativeFM.BaseChangeMates.PullPushData.pushId_eq
#print axioms RelativeFM.BaseChangeMates.PullPushData.pullComp_eq
#print axioms RelativeFM.BaseChangeMates.PullPushData.pullId_eq
#print axioms RelativeFM.BaseChangeMates.PullPushData.ofPush
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.crossComp_eq
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.crossId_eq
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.ofPullPushData
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.ofPull
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.ofPush
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.isAdjointTriple
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.ofIsAdjointTriple
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.existsUnique_isAdjointTriple_of_pull
#print axioms RelativeFM.BaseChangeMates.AdjointTriple.existsUnique_isAdjointTriple_of_push
-- The pullback pseudofunctor and its restrictions (`…/Mates/PullPseudofunctor.lean`,
-- `…/Mates/Restrict.lean`, `…/Mates/RestrictTheta.lean`):
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.toPullPushData
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.restrict
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.theta_app_hom
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.isIso_theta_iff
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.thetaLift
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.thetaLift_app_hom
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.theta_eq_thetaLift
#print axioms RelativeFM.BaseChangeMates.PullPseudofunctor.Restriction.theta_eq_of_app
-- GL26 Remark C.5 (e) (`ForMathlib/CategoryTheory/Adjunction/FullyFaithful.lean`):
#print axioms CategoryTheory.Adjunction.isIso_unit_iff_of_adjunction
#print axioms CategoryTheory.Adjunction.isIso_counit_iff_of_adjunction
#print axioms CategoryTheory.mateEquiv_op
#print axioms CategoryTheory.conjugateEquiv_op
-- GL26 Lemmas 6.11, 10.1, 10.2 in the cube of Setup 2.20 (`BaseChange/IntegralTransformCube.lean`):
#print axioms RelativeFM.FMCube.nonempty_alphaIso
#print axioms RelativeFM.FMCube.nonempty_betaIso
#print axioms RelativeFM.FMCube.mateEquiv_alpha_eq_beta
#print axioms RelativeFM.FMCube.mateEquiv_symm_beta_eq_alpha
#print axioms RelativeFM.FMCube.mateEquiv_alphaIso_hom_eq_betaIso_hom
#print axioms RelativeFM.FMCube.constFMCube_flatBaseChangeLeft
#print axioms RelativeFM.FMCube.constFMCube_flatBaseChangeRight
#print axioms RelativeFM.FMCube.constFMCube_projectionFormula
#print axioms RelativeFM.mates_hom_square
#print axioms RelativeFM.mates_hom_square_eq_mate
#print axioms RelativeFM.mate_eq_tfae
#print axioms RelativeFM.unit_isMate
#print axioms RelativeFM.counit_isMate
#print axioms RelativeFM.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.conjugateEquiv_comp_of_eq
#print axioms RelativeFM.Trinatural.isIso_iff_of_precomp_essentiallyDense₀
#print axioms RelativeFM.Trinatural.isIso_iff_of_precomp_isEssentiallyDense
#print axioms RelativeFM.isEssentiallyDense_iff_essentiallyDense₀
#print axioms RelativeFM.isEssentiallyDense_id
#print axioms RelativeFM.Adjunction.exists_mapCompactObjects_iso_of_adjunction
#print axioms RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence
#print axioms RelativeFM.Adjunction.isCompactAb_leftAdjoint_obj
#print axioms RelativeFM.Trinatural.ofNatTrans
#print axioms RelativeFM.Trans.areMates_tfae_isTransAdjunction
#print axioms RelativeFM.Trans.instBicategory
#print axioms RelativeFM.Trans.instStrict
#print axioms RelativeFM.Trans.forget
#print axioms RelativeFM.Trans.forget_map₂_injective
#print axioms RelativeFM.Trans.TwoCellData.eq_ofBicategory
#print axioms RelativeFM.Trans.TwoCellData.ofBicategory_isOverCat
#print axioms RelativeFM.Trans.TwoCellData.isBicategory_ofBicategory
#print axioms RelativeFM.Trans.TwoCellData.isBicategory_of_isOverCat
#print axioms RelativeFM.Trans.TwoCellData.existsUnique_isBicategory_isOverCat
#print axioms RelativeFM.Trans.IsTransnatural.hcomp
#print axioms RelativeFM.Trans.isTransAdjunction_iff
#print axioms RelativeFM.Trans.areMates_tfae
#print axioms RelativeFM.Trans.isAdjunctionInTrans_id
#print axioms RelativeFM.Trans.nonempty_transadjunction_transequivalence_id
#print axioms RelativeFM.Trans.isAdjunctionInTrans_ofId
#print axioms RelativeFM.Trans.existsUnique_isTransAdjunction
#print axioms RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction
#print axioms RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural
-- GL26 Definitions B.8, B.9, the 2-category `Triang` (`Prelim/TriangTwoCategory.lean`):
#print axioms RelativeFM.Triang.instBicategory
#print axioms RelativeFM.Triang.forget
#print axioms RelativeFM.Triang.forget_faithful
#print axioms RelativeFM.Triang.adjunctionOfCommShift
#print axioms RelativeFM.Triang.Adjunction.toCat
#print axioms RelativeFM.Triang.isAdjunctionInTriang_iff
#print axioms RelativeFM.Triang.nonempty_triangCat
#print axioms RelativeFM.Triang.nonempty_adjunction
-- GL26 Lemma C.1 in a bicategory and in `Triang` (`Prelim/AdjunctionUnitsBicategory.lean`):
#print axioms RelativeFM.Bicategorical.unitsComparison_eq_conjugateEquiv
#print axioms RelativeFM.Bicategorical.unit_eq_iff
#print axioms RelativeFM.Bicategorical.counit_eq_iff
#print axioms RelativeFM.Bicategorical.unit_comp_whiskerLeft_unitsComparison
#print axioms RelativeFM.Bicategorical.unitsComparison_whiskerRight_comp_counit
#print axioms RelativeFM.Bicategorical.unitsComparisonIso_spec
#print axioms RelativeFM.Bicategorical.exists_iso_hom_eq_unitsComparison
#print axioms RelativeFM.Bicategorical.exists_adjunction_unit_eq_and_counit_eq
#print axioms RelativeFM.Triang.twist_and_unitsComparisonIso_spec
#print axioms RelativeFM.Triang.unitsComparison_τ
#print axioms RelativeFM.Adjunction.twist_commShift
#print axioms RelativeFM.Adjunction.unitsComparison_commShift
-- GL26 Lemmas 7.4, 7.6, 7.9 in a bicategory and in `Triang` (`Prelim/MatesBicategory.lean`):
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_iff_unitSquare
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_iff_counitSquare
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_tfae
#print axioms RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq
#print axioms RelativeFM.Triang.mateEquiv_τ
#print axioms RelativeFM.Triang.conjugateEquiv_τ
#print axioms RelativeFM.Triang.mateEquiv_eq_tfae
#print axioms RelativeFM.Triang.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.Triang.conjugateEquiv_comp_of_eq
-- GL26 Lemma-Definition 7.10 in a bicategory and in `Triang`
-- (`Prelim/AdjointEquivalenceBicategory.lean`):
#print axioms RelativeFM.Bicategorical.postcompAdjunction
#print axioms RelativeFM.Bicategorical.representablyFullyFaithful_left_iff_isIso_unit
#print axioms RelativeFM.Bicategorical.representablyFullyFaithful_right_iff_isIso_counit
#print axioms RelativeFM.Bicategorical.leftComparison_eq_conjugateEquiv_symm
#print axioms RelativeFM.Bicategorical.unit_comp_leftComparison_whiskerRight
#print axioms RelativeFM.Bicategorical.whiskerLeft_leftComparison_comp_counit
#print axioms RelativeFM.Bicategorical.adjunction_isEquivalence_tfae
#print axioms RelativeFM.Triang.adjunction_isEquivalence_tfae
-- GL26 Lemma 7.2(1), Remark 7.5(1) (`Prelim/MatesBicategory.lean`) and Lemma 7.11
-- (`Prelim/AdjointEquivalenceBicategory.lean`, `Prelim/MatesCalculus.lean`):
#print axioms RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.mateEquiv_id_eq_unit
#print axioms RelativeFM.Bicategorical.mateEquiv_counit_eq_id
#print axioms RelativeFM.Bicategorical.isIso_conjugateEquiv_iff
#print axioms RelativeFM.Bicategorical.conjugateEquiv_inv_eq_inv
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_symm
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff
#print axioms RelativeFM.Bicategorical.IsEquivalence.exists_leftAdjoint
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms RelativeFM.isIso_conjugateEquiv_iff
#print axioms RelativeFM.conjugateEquiv_inv_eq_inv
#print axioms RelativeFM.isIso_mate_iff_of_isEquivalence
-- GL26 Lemma B.4 from Lemma 7.4, Lemma B.10(1) uniqueness (`Prelim/AppendixB.lean`):
#print axioms RelativeFM.Trans.counitTransnatural_iff_counitSquare
#print axioms RelativeFM.Trans.unitTransnatural_iff_unitSquare
#print axioms RelativeFM.Trans.homSquare_iff_homLadder
#print axioms RelativeFM.unitTransnatural_commShiftIso
#print axioms RelativeFM.existsUnique_unitTransnatural
#print axioms RelativeFM.unitTransnatural_rightAdjointCommShift
#print axioms RelativeFM.counitTransnatural_commShiftIso
#print axioms RelativeFM.counitTransnatural_leftAdjointCommShift
-- GL26 Lemma B.5(1), Lemma B.10(1) for left adjoints (`Prelim/AppendixB.lean`); the remark after
-- Lemma C.1, the action of `Aut(F)` (`Prelim/AdjunctionUnits.lean`):
#print axioms RelativeFM.Trans.existsUnique_isTransAdjunction_left
#print axioms RelativeFM.Trans.isRightAdjoint_iff_exists_isTransAdjunction
#print axioms RelativeFM.isTriangulated_leftAdjoint_and_isTrinatural
#print axioms RelativeFM.existsUnique_counitTransnatural
#print axioms RelativeFM.Adjunction.twistLeft
#print axioms RelativeFM.Adjunction.twistLeft_trans
#print axioms RelativeFM.Adjunction.existsUnique_twistLeft_eq
#print axioms RelativeFM.Adjunction.twist_twistLeft
#print axioms RelativeFM.Bicategorical.twistLeft
#print axioms RelativeFM.Bicategorical.twist_twistLeft
#print axioms RelativeFM.Bicategorical.conjugateAutMulEquiv
#print axioms RelativeFM.Bicategorical.exists_mulEquiv_aut_conjugateEquiv
#print axioms RelativeFM.Bicategorical.existsUnique_aut_smul_eq
#print axioms RelativeFM.Bicategorical.existsUnique_autOp_smul_eq
#print axioms RelativeFM.Bicategorical.exists_mulAction_aut_existsUnique_smul_eq
#print axioms RelativeFM.Bicategorical.exists_mulAction_autOp_existsUnique_smul_eq
#print axioms RelativeFM.Bicategorical.exists_mulAction_aut_autOp_smulCommClass
#print axioms RelativeFM.Adjunction.nonempty_iso_triangle_unit_and_counit
#print axioms RelativeFM.not_isIso_grpCatAdj_unit_app_pEmpty
#print axioms RelativeFM.exists_isIso_not_isIso_mate
-- GL26 Definition B.8: `Triang` is strict and a 2-subcategory of `Trans`
-- (`Prelim/TriangTwoCategory.lean`):
#print axioms RelativeFM.Triang.instStrict
#print axioms RelativeFM.Triang.toTrans
#print axioms RelativeFM.Triang.toTrans_map₂_bijective
-- GL26 Definition B.8, the 2-functor to the printed `Trans`; Lemma B.10 and Lemma B.5 in the
-- 2-categories (`…/TwoCategory/Triangulated.lean`, `…/TwoCategory/Translation.lean`,
-- `ForMathlib/CategoryTheory/Shift/CommShift.lean`, `ForMathlib/CategoryTheory/Bicategory/`):
#print axioms CategoryTheory.Functor.CommShift.ext
#print axioms CategoryTheory.Functor.CommShift.isoAdd'_left_injective
#print axioms CategoryTheory.Functor.CommShift.ext_of_one
#print axioms RelativeFM.commShift_eq_leftAdjointCommShift_of_isTrinatural_counit
#print axioms CategoryTheory.StrictPseudofunctor.ext_of_toPrelaxFunctor
#print axioms CategoryTheory.Bicategory.InducedBicategory.eqToHom_comp_comp_eqToHom_hom
#print axioms RelativeFM.isLeftAdjoint_iff_exists_isTrinatural
#print axioms RelativeFM.isRightAdjoint_iff_exists_isTrinatural
#print axioms RelativeFM.Triang.toCatWithTranslation
#print axioms RelativeFM.Triang.toCatWithTranslation_comp_toTrans
#print axioms RelativeFM.Triang.toCatWithTranslation_map_injective
#print axioms RelativeFM.Triang.toCatWithTranslation_map₂_bijective
#print axioms RelativeFM.Triang.Hom.rightAdjoint
#print axioms RelativeFM.Triang.Hom.leftAdjoint
#print axioms RelativeFM.Triang.isAdjunctionInTriang_rightAdjoint
#print axioms RelativeFM.Triang.eq_rightAdjoint_of_isAdjunctionInTriang
#print axioms RelativeFM.Triang.isLeftAdjoint_iff
#print axioms RelativeFM.Triang.isAdjunctionInTriang_leftAdjoint
#print axioms RelativeFM.Triang.eq_leftAdjoint_of_isAdjunctionInTriang
#print axioms RelativeFM.Triang.isRightAdjoint_iff
#print axioms RelativeFM.Triang.isEquivalence_iff_exists_triequivalence
#print axioms RelativeFM.Trans.CatWithTranslation.Transadjunction.toCat
#print axioms RelativeFM.Trans.CatWithTranslation.isLeftAdjoint_iff
#print axioms RelativeFM.Trans.CatWithTranslation.isRightAdjoint_iff
#print axioms RelativeFM.Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence
-- Non-vacuity: the identity of a triangulated category, and of a category with translation,
-- has both adjoints and is an equivalence in the 2-category.
example (X : RelativeFM.Triang.TriangCat.{0, 1}) :
    CategoryTheory.Bicategory.IsLeftAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      CategoryTheory.Bicategory.IsRightAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      ∃ e : RelativeFM.Triang.Triequivalence X X, e.hom = CategoryTheory.CategoryStruct.id X :=
  ⟨(RelativeFM.Triang.isLeftAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsLeftAdjoint),
    (RelativeFM.Triang.isRightAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsRightAdjoint),
    (RelativeFM.Triang.isEquivalence_iff_exists_triequivalence _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence)⟩
example (X : RelativeFM.Trans.CatWithTranslation.{0, 1}) :
    CategoryTheory.Bicategory.IsLeftAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      CategoryTheory.Bicategory.IsRightAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      ∃ e : RelativeFM.Trans.CatWithTranslation.Transequivalence X X,
        e.hom = CategoryTheory.CategoryStruct.id X :=
  ⟨(RelativeFM.Trans.CatWithTranslation.isLeftAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsLeftAdjoint),
    (RelativeFM.Trans.CatWithTranslation.isRightAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsRightAdjoint),
    (RelativeFM.Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence)⟩
-- GL26 Definition B.1(1), Lemma B.2 with autoequivalences (`Prelim/TransTwoCategory.lean`):
#print axioms RelativeFM.Trans.CatWithTranslation.instBicategory
#print axioms RelativeFM.Trans.CatWithTranslation.instStrict
#print axioms RelativeFM.Trans.CatWithTranslation.forget
#print axioms RelativeFM.Trans.CatWithTranslation.forget_map₂_injective
#print axioms RelativeFM.Trans.CatWithTranslation.existsUnique_twoCellData
#print axioms RelativeFM.Trans.CatWithTranslation.adjunctionMk
#print axioms RelativeFM.Trans.CatWithTranslation.adjunctionHom
#print axioms RelativeFM.Trans.CatWithTranslation.isAdjunctionInTrans_iff
#print axioms RelativeFM.Trans.CatWithTranslation.areMates_tfae
#print axioms RelativeFM.Trans.CatWithTranslation.existsUnique_isAdjunctionInTrans
#print axioms RelativeFM.Trans.CatWithTranslation.nonempty_transadjunction_transequivalence_id
#print axioms RelativeFM.isTrinatural_iff
#print axioms RelativeFM.isTrinaturalTriangulated_iff
#print axioms RelativeFM.isTrinatural_tfae
#print axioms RelativeFM.natTransCommShift_of_one
#print axioms RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural
#print axioms RelativeFM.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit
#print axioms RelativeFM.commShiftIso_inv_eq_mate_of_isTrinatural_unit
#print axioms RelativeFM.isEquivalence_iff_exists_isTrinatural


-- Change of the generator and the `t`-structure of weak approximation data
-- (`WeakApproximability/GeneratorChange.lean`, `WeakApproximability/TStructureEquivalence.lean`)
#print axioms RelativeWeakApprox.envelope_le_envelope_of_mem
#print axioms RelativeWeakApprox.triangEnvelope_le_boundedEnvelope
#print axioms RelativeWeakApprox.triangEnvelope_le_homVanishesBelow
#print axioms RelativeWeakApprox.exists_changeGenerator
#print axioms RelativeWeakApprox.PaperM2.PaperWeakApproximationData.rebaseTStructure
#print axioms RelativeWeakApprox.coprod_shiftTail_shift
-- Neeman's preferred equivalence class (`PreferredEquivalence/PreferredClass.lean`)
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_refl
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_symm
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_trans
#print axioms RelativeFM.Spaces.AppendixA.inPreferredClass_of_compactlyGenerated
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_of_isClassicalGeneratorOnCompacts
#print axioms CochainComplex.mappingCone.smulConeSwapIso
-- The `t`-structure compactly generated by the generator of weak approximation data:
#print axioms RelativeWeakApprox.CompactTStructureW6.compactTStructure_le_zero
#print axioms RelativeWeakApprox.WABoundsW6.le_of_forall_hom_shift_neg_eq_zero
#print axioms RelativeWeakApprox.WABoundsW6.ge_of_hom_vanishing
#print axioms RelativeWeakApprox.PaperHypothesesW6.inPreferredClass_of_paperData
#print axioms RelativeWeakApprox.PaperHypothesesW6.exists_paperData_at_compactlyGenerated
-- Direct sums indexed by a universe `w` independent of the Hom universe
-- (`FourierMukai/WeakApproximability/SumUniverse*.lean`,
-- `FourierMukai/WeakApproximability/SmallModel.lean`):
#print axioms RelativeWeakApprox.SumUniverse.isCompactAb_iff
#print axioms RelativeWeakApprox.SumUniverse.isCompactAb_functor_obj_iff
#print axioms RelativeWeakApprox.SumUniverse.coprod_eq
#print axioms RelativeWeakApprox.SumUniverse.envelope_eq
#print axioms RelativeWeakApprox.SumUniverse.satisfiesPaperWA_iff
#print axioms RelativeWeakApprox.SumUniverse.isClassicalGeneratorOnCompacts_iff
#print axioms RelativeWeakApprox.SumUniverse.exists_triangulatedEquivalence_of_locallySmall
#print axioms RelativeWeakApprox.SumUniverse.satisfiesPaperWA_iff_of_equivalence
#print axioms RelativeWeakApprox.SumUniverse.isPaperGenerator_functor_obj_iff
#print axioms RelativeWeakApprox.SumUniverse.Recollement.transport
#print axioms RelativeWeakApprox.SumUniverse.inPreferredClass_iff
#print axioms RelativeWeakApprox.SumUniverse.inPreferredClass_transport
#print axioms RelativeWeakApprox.ZeroSubcategory.satisfiesPaperWA_sumUniverse
#print axioms RelativeWeakApprox.ZeroSubcategory.isZero
#print axioms RelativeWeakApprox.ZeroSubcategory.mem_distTriang
#print axioms RelativeWeakApprox.ZeroSubcategory.satisfiesPaperWA
-- Seidel–Thomas, Proposition 2.10 (the twist along a spherical object),
-- `FourierMukai/Examples/SphericalTwist/`
#print axioms RelativeFM.SphericalTwist.moduleEndLeft
#print axioms RelativeFM.SphericalTwist.exists_dual_family
#print axioms RelativeFM.SphericalTwist.bijective_comp_of_iso
#print axioms RelativeFM.SphericalTwist.hom_shift_neg_one_eq_zero
#print axioms RelativeFM.SphericalTwist.hom_eq_zero_of_distTriang
#print axioms RelativeFM.SphericalTwist.isIso_of_spanning
#print axioms RelativeFM.SphericalTwist.isEquivalence_of_spanning
#print axioms RelativeFM.SphericalTwist.EvaluationData.exists_iso_twist
#print axioms RelativeFM.SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily
#print axioms RelativeFM.SphericalTwist.isIso_shift_of_ne_zero
#print axioms RelativeFM.SphericalTwist.shiftHom_ne_zero
#print axioms RelativeFM.SphericalTwist.exists_comp_shiftHom
#print axioms RelativeFM.SphericalTwist.exists_shiftHom_comp
#print axioms RelativeFM.SphericalTwist.hom_shift_eq_zero
#print axioms RelativeFM.SphericalTwist.isSphericalFamily_shift
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist_of_linear
#print axioms RelativeFM.SphericalTwist.existsUnique_desc_of_isColimit
#print axioms RelativeFM.SphericalTwist.NonVacuity.exists_finset_forall_eq_sum_comp
#print axioms RelativeFM.SphericalTwist.NonVacuity.evaluationDataZero
#print axioms RelativeFM.SphericalTwist.NonVacuity.isEquivalence_id_of_spanning
-- General results at Mathlib's paths (`FourierMukai/ForMathlib/`):
#print axioms CategoryTheory.Subobject.eq_top_of_forall_imageSubobject_comp_le
#print axioms HasPolynomialGrowth.add
#print axioms HasPolynomialGrowth.of_forall_ge
#print axioms hasPolynomialGrowth_iff_real
#print axioms HasPolynomialGrowth.of_isBigO_even_odd
#print axioms CategoryTheory.HasPolynomialExtGrowth.of_isZero
#print axioms CategoryTheory.HasPolynomialExtGrowth.of_biprod
#print axioms CategoryTheory.hasPolynomialExtGrowth_iff_hasPolynomialGrowth_finrank
#print axioms CategoryTheory.HasPolynomialExtGrowth.of_map
#print axioms CategoryTheory.hasPolynomialExtGrowth_map_iff
#print axioms IsLocalRing.bettiNumber_eq_zero_of_hasProjectiveDimensionLT
#print axioms Module.length_linearMap_of_free
#print axioms CategoryTheory.ProjectiveResolution.length_ext_eq
#print axioms IsLocalRing.exists_projectiveResolution_range_le_smul_top
#print axioms MvPolynomial.aevalOfCommute_X
#print axioms MvPolynomial.moduleOfCommute_smul_mem
#print axioms DirectSum.of_apply_eq_of_homogeneous
#print axioms DirectSum.of_apply_mem_span_of_homogeneous
#print axioms DirectSum.finite_mvPolynomial_of_ker_le_range
#print axioms MvPolynomial.eq_aevalOfCommute
#print axioms SymmetricAlgebra.liftOfCommute_ι
#print axioms SymmetricAlgebra.moduleOfCommute_ι_smul_of
#print axioms DirectSum.homogeneousEnd_of
#print axioms DirectSum.commute_homogeneousEnd
#print axioms SymmetricAlgebra.eq_liftOfCommute
#print axioms Fin.prod_Iio_succ
#print axioms Fin.sum_Iio_succ
#print axioms Fin.prod_Iic_succ
#print axioms Fin.sum_Iic_succ
#print axioms ModuleCat.freeResolution
#print axioms ModuleCat.exists_freeResolutionComplex_X_iso_free
#print axioms HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective
#print axioms CochainComplex.isKProjective_mappingCone
#print axioms CochainComplex.exists_projective_resolution_of_isStrictlyLE
#print axioms HomotopyCategory.isColimitCoproductCofan
#print axioms DerivedCategory.isColimitCoproductCofan
#print axioms DerivedCategory.hasCoproduct_of_kProjectiveResolution
#print axioms CategoryTheory.Limits.Telescope.splitting
#print axioms CochainComplex.isKProjective_colimit_of_splitMono
#print axioms CategoryTheory.ObjectProperty.inverseImageιEquivalence
#print axioms CategoryTheory.Functor.preservesBiproductsOfShape_of_additive
-- Lan26k Lemmas 6.7 and 6.8 (`ForMathlib/CategoryTheory/Triangulated/OrthogonalDecomposition/`):
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isStableUnderRetracts
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isZero
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.map
#print axioms CategoryTheory.ObjectProperty.isIndecomposable_map_iff
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.existsUnique_equiv
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.of_isEmpty
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.of_unique
#print axioms Ideal.fg_span_singleton
-- The results that use Stacks 09SR and 09SN from AxiomMath are in `FourierMukaiSpaces`; their
-- `#print axioms` lines are in `FourierMukaiTest/AuditSpaces.lean`.
#print axioms Submodule.notMem_span_image_compl_of_card_eq_spanFinrank
#print axioms Submodule.FG.exists_le_sup_span_range_and_notMem_sup_span
#print axioms Submodule.FG.exists_sumElim_le_sup_span_and_notMem_sup_span
-- Stacks 09SR and 09SN are discharged from AxiomMath/Stacks in the `FourierMukaiSpaces` library
-- (not a default target, so not imported here): the `#print axioms` lines for
-- `RelativeFM.Spaces.Stacks.{tag09SRPaper, tag09SN,
-- satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement,
-- isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb,
-- isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator,
-- ...}` are at the end of
-- `FourierMukai/CategoricalPreliminaries/{Bridges,Tags,Corollaries}.lean`.

-- LP26 Remarks 3.2(1), 4.9 and 5.1.
#print axioms RelativeWeakApprox.exists_distTriang_cones_comp
#print axioms RelativeWeakApprox.PaperM2.GluingSetup.nonempty_pLift_of_envelope
#print axioms RelativeWeakApprox.PaperM2.GluingSetup.exists_distTriang_of_stages
#print axioms RelativeWeakApprox.PaperM2.exists_distTriang_envelope_le_neg_one_of_le

-- LP26 Setup 4.4: the conclusions of Lemma 4.3(2)–(3) and the non-vacuity of the setup.
#print axioms RelativeWeakApprox.PaperM2.GluingSetup.G_compact
#print axioms RelativeWeakApprox.PaperM2.GluingSetup.G_paperGenerates
#print axioms RelativeWeakApprox.PaperM2.GluingSetup.tD_le_zero_eq_coprod
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.nonempty_gluingSetup_zeroSub

-- LP26 Definition 2.1 as a predicate on the triple, its monotonicity in the bound, and its
-- non-vacuity; Setup 4.4's positive bound.
#print axioms RelativeWeakApprox.PaperM2.IsWeakApproximationData.mono
#print axioms RelativeWeakApprox.PaperM2.PaperWeakApproximationData.isWeakApproximationData_of_eq
#print axioms RelativeWeakApprox.ZeroSubcategory.isWeakApproximationData
#print axioms RelativeWeakApprox.PaperM2.GluingSetup.A_pos
#print axioms CategoryTheory.Adjunction.mateUnitCounitSquares

-- Lan26l, Section 4: the operator of a unit of a bifunctor commuting with the shifts, and the
-- linear structure of the derived category of modules over an algebra.
#print axioms CategoryTheory.Functor.unitShiftedHomAction_naturality
#print axioms CategoryTheory.Functor.unitShiftedHomAction_shift
#print axioms CategoryTheory.Functor.unitShiftedHomAction_shift_of_even
#print axioms CategoryTheory.Functor.unitShiftedHomAction_add
#print axioms CategoryTheory.Functor.unitShiftedHomAction_smul
#print axioms DerivedCategory.smul_eq_algebraMap_smul

-- Lan26l, Remark 4.3: the bar resolution of an adjunction ([Wei94, §8.6.12]).
#print axioms CategoryTheory.Adjunction.barD_comp_barD
#print axioms CategoryTheory.Adjunction.barComplex
#print axioms CategoryTheory.Adjunction.barAugmentation
#print axioms CategoryTheory.Adjunction.barHomotopyEquiv
#print axioms CategoryTheory.Adjunction.quasiIso_barAugmentation
#print axioms CategoryTheory.Adjunction.projective_barObj_succ
#print axioms ModuleCat.barResolution
#print axioms ModuleCat.extendRestrictScalarsAdj_barD_succ_mk
#print axioms ModuleCat.projective_barResolution_X
#print axioms ModuleCat.barProjectiveResolution
#print axioms ModuleCat.quasiIso_extendScalars_map_barResolutionAugmentation
#print axioms ModuleCat.ExtendScalars.mk_mul_map
#print axioms ModuleCat.ExtendScalars.homEquiv_symm_mk
#print axioms ModuleCat.ExtendScalars.isIso_homEquiv_symm_of_surjective
#print axioms ModuleCat.extendScalarsBaseChange
#print axioms ModuleCat.instIsIsoExtendScalarsBaseChange
#print axioms ModuleCat.extendScalarsBaseChangeIso
#print axioms CommRingCat.isPushout_includeLeft_map
#print axioms CommRingCat.isPushout_includeRight_map
#print axioms ModuleCat.preservesProjectiveObjects_restrictScalars
#print axioms ModuleCat.tensorLeftIsoExtendRestrictScalars
#print axioms CategoryTheory.ShortComplex.moduleCatHomologyClass_eq_zero_iff
#print axioms CategoryTheory.ShortComplex.homologyMap_moduleCatHomologyClass
#print axioms HomologicalComplex.homologyMap_moduleCatHomologyClass
#print axioms CategoryTheory.ShortComplex.ShortExact.δ_moduleCatHomologyClass
#print axioms CategoryTheory.ProjectiveResolution.homologyMap_comp_homologyZeroToObj
#print axioms ModuleCat.tensorShortComplex_shortExact
#print axioms ModuleCat.isIso_δ_tensorShortComplex
#print axioms DerivedCategory.isoSingleFunctorHomology_hom_naturality
#print axioms ModuleCat.preservesProjectiveObjects_extendScalars_comp_restrictScalars
-- Additivity of the rank at a prime
#print axioms Module.finrank_eq_add_of_exact
#print axioms Module.rankAtStalk_eq_add_of_exact
-- Generators of the kernel of a map out of a quotient
#print axioms Ideal.span_range_eq_ker_of_ker_comp_eq
-- The part of degree zero of the exterior algebra; semilinear product and function-module maps
#print axioms ExteriorAlgebra.mem_exteriorPower_zero_iff
#print axioms LinearMap.prodMapₛₗ
#print axioms Submodule.baseChange_induction
#print axioms HomologicalComplex.iCycles_injective
#print axioms Fin.snocLinearEquiv_single_zero
#print axioms Ideal.mem_span_insert_iff_exists_smul_mk_eq
#print axioms RingHom.compLeftₛₗ
-- `FourierMukai/CategoricalPreliminaries/CompactObjects.lean`
#print axioms RelativeFM.factorsFinitelyOfSize_enlarge
#print axioms RelativeFM.factorsFinitelyOfSize_of_equivalence
#print axioms RelativeFM.small_nonzeroSupport
-- `FourierMukai/WeakApproximability/Affine/CoprodOfComplexes.lean`
#print axioms RelativeWeakApprox.Affine.coprod_Q_obj_of_support
#print axioms RelativeWeakApprox.Affine.coprod_Q_coproductComplex
#print axioms RelativeWeakApprox.Affine.brutalFiltration
#print axioms RelativeWeakApprox.Affine.coprod_Q_telescopeCoproduct
#print axioms RelativeWeakApprox.Affine.coprod_Q_pt_of_telescope
#print axioms RelativeWeakApprox.Affine.quasiIso_colimitToA_brutal
#print axioms RelativeWeakApprox.Affine.coprod_Q_obj_projective_of_isStrictlyLE_zero
-- `FourierMukai/WeakApproximability/CompactAb.lean`
#print axioms RelativeWeakApprox.isCompactAb_of_fullyFaithful
-- Sequences with first differences of polynomial growth, for [Lan26l] Lemma 5.4
-- (`FourierMukai/ForMathlib/Analysis/Asymptotics/ForwardDifference.lean`):
#print axioms Asymptotics.abs_le_add_mul_pow_succ_of_abs_sub_le
#print axioms Asymptotics.isBigO_pow_succ_of_isBigO_sub
-- More estimates on sequences; exact sequences of vector spaces, for [Lan26l] Lemma 5.4
-- (`FourierMukai/ForMathlib/Analysis/Asymptotics/ForwardDifference.lean`,
-- `FourierMukai/ForMathlib/LinearAlgebra/FiniteDimensional/Exact.lean`):
#print axioms Asymptotics.isBigO_pow_succ_of_le_add
#print axioms Asymptotics.isBigO_natCast_pow_pow_succ
#print axioms Asymptotics.IsBigO.natCast_of_le_add
#print axioms Module.finrank_le_add_of_exact
#print axioms IsLocalRing.complexity_le_iff
#print axioms IsLocalRing.complexity_ne_top_iff_hasPolynomialGrowth
#print axioms Module.length_eq_of_addEquiv_of_surjective
#print axioms Module.length_linearMap_of_free
#print axioms Module.length_subquotient_congr
#print axioms Module.length_pi_subquotient
#print axioms ModuleCat.extendScalarsExtAddEquiv_smul
#print axioms ModuleCat.length_ext_eq_of_exact
#print axioms IsLocalRing.extendScalarsResidueFieldIso
#print axioms IsLocalRing.restrictScalarsResidueFieldIso
#print axioms IsLocalRing.bettiNumber_residueField_eq_of_flat
#print axioms IsLocalRing.bettiNumber_adicCompletion
#print axioms IsLocalRing.poincareSeries_adicCompletion
#print axioms IsLocalRing.poincareSeries_residueField_eq_of_bijective
#print axioms RingTheory.Sequence.IsRegular.map_quotient_span_singleton
#print axioms CategoryTheory.ProjectiveResolution.length_ext_eq
#print axioms ChainComplex.Shamash.d_comp_d
#print axioms ChainComplex.Shamash.length_homSeqCohomology
#print axioms ChainComplex.Shamash.length_homSeqCohomology_reduceMap
#print axioms Module.length_subquotient_restrictScalars
#print axioms Nat.add_choose_le_succ_pow
#print axioms Nat.pow_le_factorial_mul_add_choose
#print axioms PowerSeries.mul_one_sub_pow_eq_of_mul_one_sub_sq_pow_eq
#print axioms PowerSeries.coeff_one_add_X_pow
#print axioms PowerSeries.coeff_of_mul_one_sub_pow_succ_eq
#print axioms exists_natCast_eq_ringKrullDim
#print axioms IsLocalRing.bettiNumber_eq_sum_of_poincareSeries_mul_one_sub_pow_succ_eq
#print axioms IsLocalRing.complexity_eq_zero_of_poincareSeries_eq
#print axioms IsLocalRing.complexity_eq_succ_of_poincareSeries_mul_one_sub_pow_succ_eq
#print axioms HasPolynomialGrowth.const_mul
#print axioms hasPolynomialGrowth_const_mul_iff
#print axioms Finset.lcm_pos_of_forall_pos
#print axioms Finset.choose_le_ncard_weight_eq
#print axioms HasPolynomialGrowth.finite_of_card_weight_le
#print axioms WellFounded.exists_forall_of_forall_exists
#print axioms CategoryTheory.ShortComplex.exists_f_eq_of_quasiIso
#print axioms HomologicalComplex.exists_d_eq_of_epi_of_quasiIso
#print axioms CategoryTheory.ShortComplex.exists_f_eq_sub_of_quasiIso
