/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai
import FourierMukai.WeakApproximability.GluingNonVacuity
import FourierMukai.WeakApproximability.PreferredClassTransport

/-!
# Axiom audit

Run `lean FourierMukaiTest/Audit.lean` to print the axioms of the headline declarations.
None depends on `sorryAx`: the tree has no `sorry`.
-/


-- Proved (no `sorryAx` expected):
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isIso_app_shift
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isIso_app_zero
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isIso_app_of_distinguished
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isoLocus_isTriangulated
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isoLocus_isClosedUnderIsomorphisms
-- Audit: the Type-valued `IsCompact` is uninhabited
-- (`FourierMukai/CategoricalPreliminaries/CompactnessRefutation.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.not_isCompact_of_hasZeroObject
-- Non-vacuity of the additive compactness used by Lemmas 2.4 and 2.5:
-- One direction of Lemma 2.4 (`FourierMukai/CategoricalPreliminaries/CompactGeneration.lean`):
#print axioms
    FourierMukai.CategoricalPreliminaries.ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top
#print axioms FourierMukai.CategoricalPreliminaries.isZeroDetecting_of_isLocalizingGenerator
-- Neeman 1996, Theorem 5.1 (both directions; used by GL26 Lemma 5.11):
#print axioms
    FourierMukai.CategoricalPreliminaries.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.bijective_postcomp_sigmaComparison
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_of_detects
#print axioms
    FourierMukai.CategoricalPreliminaries.Adjunction.left_adjoint_additive_of_pretriangulated
#print axioms
    FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_of_isCompactAb
#print axioms
    FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff_of_isStableUnderShift
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff
#print axioms
    FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff_of_singlyCompactlyGenerated
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.id
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.comp
#print axioms FourierMukai.CategoricalPreliminaries.isIso_app_of_retract
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isoLocus_isStableUnderRetracts
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isIso_of_isClassicalGenerator
#print axioms FourierMukai.CategoricalPreliminaries.isIso_app_coproduct
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.isIso_app_coprod
#print axioms FourierMukai.CategoricalPreliminaries.mate_eq_mateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.isIso_mate_iff
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twist
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.twist
#print axioms FourierMukai.CategoricalPreliminaries.unitsComparisonIso_spec
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.existsUnique_twist_eq
#print axioms FourierMukai.CategoricalPreliminaries.representablyFullyFaithful_iff
#print axioms FourierMukai.CategoricalPreliminaries.adjunction_isEquivalence_tfae
-- GL26 Definition 7.7 and Lemma 7.8, the double categories of adjunctions and the mate
-- isomorphism (`FourierMukai/CategoricalPreliminaries/Mates/Double.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.lAdj
#print axioms FourierMukai.CategoricalPreliminaries.rAdj
#print axioms FourierMukai.CategoricalPreliminaries.lAdjIsoRAdj
#print axioms FourierMukai.CategoricalPreliminaries.mateEquiv_sqHComp
#print axioms FourierMukai.CategoricalPreliminaries.mateEquiv_id_square
#print axioms FourierMukai.CategoricalPreliminaries.mateEquiv_sqVComp
#print axioms FourierMukai.CategoricalPreliminaries.lAdjIsoRAdjCat
-- GL26 §7.2, Lemmas 7.12, 7.13, 7.15, 7.17
-- (`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.conjugateEquiv_lam
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.thetaLeftMate_eq_theta
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_of_isIso_xi
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.betaLeftMate_eq_beta
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.rho_vert_comp_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_vert_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.xi_vert_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_cube_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.beta_cube_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_map_beta_app_push_iff
#print axioms CategoryTheory.IsPullback.exists_cube
#print axioms CategoryTheory.IsPullback.exists_cube_of_factorizations
#print axioms CategoryTheory.Functor.isIso_map_iff_of_isZero_iff
#print axioms FourierMukai.CategoricalPreliminaries.constPullPushData
#print axioms FourierMukai.CategoricalPreliminaries.constPullPushData_isIso_theta
-- GL26 Remark 7.23 (`CategoricalPreliminaries/Mates/BaseChange.lean`,
-- `…/Mates/AdjointTriple.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.tfae_conj
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.unitSquare_pullComp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.counitSquare_pullComp
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.cross_assoc
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.cross_id_comp
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.cross_comp_id
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.dual
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.dual_theta
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.dual_xi
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.dual_beta
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.isIso_dual_theta_iff
#print axioms FourierMukai.CategoricalPreliminaries.constAdjointTriple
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
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.toPseudofunctor
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.ofPseudofunctor
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.ofPseudofunctor_toPseudofunctor
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.toPseudofunctor_ofPseudofunctor
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.equivPseudofunctor
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.pushCrossPseudofunctor
-- Non-vacuity: the pseudofunctors of the constant adjoint pair and of the constant adjoint triple.
example (S : Type) [CategoryTheory.Category.{0} S] (C : Type) [CategoryTheory.Category.{0} C] :
    CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete Sᵒᵖ)
      (CategoryTheory.Bicategory.Adj CategoryTheory.Cat.{0, 0}) :=
  (FourierMukai.CategoricalPreliminaries.constPullPushData S C).toPseudofunctor
example (S : Type) [CategoryTheory.Category.{0} S] (C : Type) [CategoryTheory.Category.{0} C] :
    CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete S)
      (CategoryTheory.Bicategory.Adj CategoryTheory.Cat.{0, 0}) :=
  (FourierMukai.CategoricalPreliminaries.constAdjointTriple S C).pushCrossPseudofunctor
-- GL26 Remark 7.23 (3), existence and uniqueness (`…/Mates/AdjointTripleExtension.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pull_assoc_of_push_assoc
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pull_id_comp_of_push_id_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pull_comp_id_of_push_comp_id
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pushComp_eq
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pushId_eq
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pullComp_eq
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.pullId_eq
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.ofPush
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.crossComp_eq
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.crossId_eq
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.ofPullPushData
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.ofPull
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.ofPush
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.isAdjointTriple
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.isAdjointTriple_iff
#print axioms FourierMukai.CategoricalPreliminaries.IsAdjointTriple.dual
#print axioms CategoryTheory.conjugateEquiv_eq_iff_homEquiv
#print axioms FourierMukai.CategoricalPreliminaries.AdjointTriple.ofIsAdjointTriple
#print axioms
    FourierMukai.CategoricalPreliminaries.AdjointTriple.existsUnique_isAdjointTriple_of_pull
#print axioms
    FourierMukai.CategoricalPreliminaries.AdjointTriple.existsUnique_isAdjointTriple_of_push
-- The pullback pseudofunctor and its restrictions (`…/Mates/PullPseudofunctor.lean`,
-- `…/Mates/Restrict.lean`, `…/Mates/RestrictTheta.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.toPullPushData
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.restrict
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.theta_app_hom
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.isIso_theta_iff
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.thetaLift
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.thetaLift_app_hom
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.theta_eq_thetaLift
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.theta_eq_of_app
-- Countable rings (`ForMathlib/Algebra/CountableRing.lean`):
#print axioms Zsqrtd.instCountable
#print axioms Polynomial.countable
#print axioms RatFunc.instCountable
-- Right adjoints of tensoring with the unit (`ForMathlib/CategoryTheory/Monoidal`) and
-- kernels of short complexes (`ForMathlib/Algebra/Homology/ShortComplex`), for GL26 Example 2.17:
#print axioms CategoryTheory.MonoidalCategory.rightUnitor_inv_whiskerLeft_unit_rightUnitor_hom
#print axioms CategoryTheory.MonoidalCategory.comp_rightUnitor_inv_comp_eq
#print axioms CategoryTheory.MonoidalCategory.tensorUnitRightAdjointIso
#print axioms CategoryTheory.MonoidalCategory.tensorUnitRightAdjointIso_hom_app
#print axioms CategoryTheory.MonoidalCategory.comp_tensorUnitRightAdjointIso_hom_app_unit
#print axioms CategoryTheory.MonoidalCategory.map_op_app_comp_tensorUnitRightAdjointIso_hom_app
#print axioms CategoryTheory.MonoidalCategory.exists_iso_map_op_app_comp_hom_eq
#print axioms CategoryTheory.ShortComplex.Exact.isoOfMono
-- GL26 Remark C.5 (e) (`CategoricalPreliminaries/Mates/AdjunctionUnits.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.isIso_unit_iff_of_adjunction
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.isIso_counit_iff_of_adjunction
#print axioms CategoryTheory.mateEquiv_op
#print axioms CategoryTheory.conjugateEquiv_op
-- GL26 Lemma 10.2 in the cube of Setup 2.20 (`BaseChange/IntegralTransformCube.lean`):
#print axioms FourierMukai.BaseChange.FMCube.counitSquare_alpha_beta
#print axioms FourierMukai.BaseChange.FMCube.mateEquiv_alpha_eq_beta
#print axioms FourierMukai.BaseChange.FMCube.mateEquiv_symm_beta_eq_alpha
#print axioms FourierMukai.CategoricalPreliminaries.mates_hom_square
#print axioms FourierMukai.CategoricalPreliminaries.mates_hom_square_eq_mate
#print axioms FourierMukai.CategoricalPreliminaries.mate_eq_tfae
#print axioms FourierMukai.CategoricalPreliminaries.unit_isMate
#print axioms FourierMukai.CategoricalPreliminaries.counit_isMate
#print axioms FourierMukai.CategoricalPreliminaries.mateEquiv_trans_mateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.conjugateEquiv_comp_of_eq
#print axioms
    FourierMukai.CategoricalPreliminaries.Trinatural.isIso_iff_of_precomp_essentiallyDense₀
#print axioms
    FourierMukai.CategoricalPreliminaries.Trinatural.isIso_iff_of_precomp_isEssentiallyDense
#print axioms FourierMukai.CategoricalPreliminaries.isEssentiallyDense_iff_essentiallyDense₀
#print axioms
    FourierMukai.CategoricalPreliminaries.Adjunction.exists_restrictFunctor_iso_of_adjunction
#print axioms
    FourierMukai.CategoricalPreliminaries.isEquivalence_iff_compactRestriction_isEquivalence
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.ofNatTrans
#print axioms FourierMukai.CategoricalPreliminaries.Trans.areMates_tfae_isTransAdjunction
#print axioms FourierMukai.CategoricalPreliminaries.Trans.instBicategory
#print axioms FourierMukai.CategoricalPreliminaries.Trans.instStrict
#print axioms FourierMukai.CategoricalPreliminaries.Trans.forget
#print axioms FourierMukai.CategoricalPreliminaries.Trans.forget_map₂_injective
#print axioms FourierMukai.CategoricalPreliminaries.Trans.TwoCellData.eq_ofBicategory
#print axioms FourierMukai.CategoricalPreliminaries.Trans.TwoCellData.ofBicategory_isOverCat
#print axioms FourierMukai.CategoricalPreliminaries.Trans.TwoCellData.isBicategory_ofBicategory
#print axioms FourierMukai.CategoricalPreliminaries.Trans.TwoCellData.isBicategory_of_isOverCat
#print axioms
    FourierMukai.CategoricalPreliminaries.Trans.TwoCellData.existsUnique_isBicategory_isOverCat
#print axioms FourierMukai.CategoricalPreliminaries.Trans.IsTransnatural.hcomp
#print axioms FourierMukai.CategoricalPreliminaries.Trans.isTransAdjunction_iff
#print axioms FourierMukai.CategoricalPreliminaries.Trans.areMates_tfae
#print axioms FourierMukai.CategoricalPreliminaries.Trans.existsUnique_isTransAdjunction
#print axioms FourierMukai.CategoricalPreliminaries.Trans.isLeftAdjoint_iff_exists_isTransAdjunction
#print axioms FourierMukai.CategoricalPreliminaries.Trans.isEquivalence_iff_exists_isTransnatural
-- GL26 Definitions B.8, B.9, the 2-category `Triang`
-- (`FourierMukai/CategoricalPreliminaries/TwoCategory/Triangulated.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Triang.instBicategory
#print axioms FourierMukai.CategoricalPreliminaries.Triang.forget
#print axioms FourierMukai.CategoricalPreliminaries.Triang.forget_faithful
#print axioms FourierMukai.CategoricalPreliminaries.Triang.adjunctionOfCommShift
#print axioms FourierMukai.CategoricalPreliminaries.Triang.Adjunction.toCat
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isAdjunctionInTriang_iff
-- GL26 Lemma C.1 in a bicategory and in `Triang`
-- (`FourierMukai/CategoricalPreliminaries/Mates/AdjunctionUnitsBicategory.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.unitsComparison_eq_conjugateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.unit_comp_hom_app_comp_hom_app
#print axioms FourierMukai.CategoricalPreliminaries.whiskerLeft_unit_comp_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.adj_id_counit_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_section_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_id_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_app_comp_map_unit_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_comp_whiskerLeft_unit
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.mate_id_eq_iff
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.unit_eq_iff
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.counit_eq_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_id_eq_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.unit_eq_comp_whiskerLeft_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.whiskerRight_comp_counit_eq_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.unit_eq_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.counit_eq_iff
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.unit_comp_whiskerLeft_unitsComparison
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.unitsComparison_whiskerRight_comp_counit
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.unitsComparisonIso_spec
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.exists_iso_hom_eq_unitsComparison
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.exists_adjunction_unit_eq_and_counit_eq
#print axioms FourierMukai.CategoricalPreliminaries.Triang.twist_and_unitsComparisonIso_spec
#print axioms FourierMukai.CategoricalPreliminaries.Triang.unitsComparison_τ
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twist_commShift
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.unitsComparison_commShift
-- GL26 Lemmas 7.4, 7.6, 7.9 in a bicategory and in `Triang`
-- (`FourierMukai/CategoricalPreliminaries/Mates/Bicategory.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_iff_unitSquare
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_iff_counitSquare
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_tfae
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_trans_mateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.conjugateEquiv_comp_of_eq
#print axioms FourierMukai.CategoricalPreliminaries.Triang.mateEquiv_τ
#print axioms FourierMukai.CategoricalPreliminaries.Triang.conjugateEquiv_τ
#print axioms FourierMukai.CategoricalPreliminaries.Triang.mateEquiv_eq_tfae
#print axioms FourierMukai.CategoricalPreliminaries.Triang.mateEquiv_trans_mateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.Triang.conjugateEquiv_comp_of_eq
-- GL26 Lemma-Definition 7.10 in a bicategory and in `Triang`
-- (`FourierMukai/CategoricalPreliminaries/Mates/AdjointEquivalenceBicategory.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.postcompAdjunction
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.representablyFullyFaithful_left_iff_isIso_unit
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.representablyFullyFaithful_right_iff_isIso_counit
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.leftComparison_eq_conjugateEquiv_symm
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.unit_comp_leftComparison_whiskerRight
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.whiskerLeft_leftComparison_comp_counit
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.adjunction_isEquivalence_tfae
#print axioms FourierMukai.CategoricalPreliminaries.Triang.adjunction_isEquivalence_tfae
-- GL26 Lemma 7.2(1), Remark 7.5(1)
-- (`FourierMukai/CategoricalPreliminaries/Mates/Bicategory.lean`) and Lemma 7.11
-- (`FourierMukai/CategoricalPreliminaries/Mates/{AdjointEquivalenceBicategory,Calculus}.lean`):
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.leftInverse_rightInverse_mateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_id_eq_unit
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.mateEquiv_counit_eq_id
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.isIso_conjugateEquiv_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.conjugateEquiv_inv_eq_inv
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_symm
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_iff
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.IsEquivalence.exists_leftAdjoint
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms FourierMukai.CategoricalPreliminaries.isIso_conjugateEquiv_iff
#print axioms FourierMukai.CategoricalPreliminaries.conjugateEquiv_inv_eq_inv
#print axioms FourierMukai.CategoricalPreliminaries.isIso_mate_iff_of_isEquivalence
-- GL26 Lemma B.4 from Lemma 7.4, Lemma B.10(1) uniqueness
-- (`FourierMukai/CategoricalPreliminaries/TwoCategory/Transadjunction.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Trans.counitTransnatural_iff_counitSquare
#print axioms FourierMukai.CategoricalPreliminaries.Trans.unitTransnatural_iff_unitSquare
#print axioms FourierMukai.CategoricalPreliminaries.Trans.homSquare_iff_homLadder
#print axioms FourierMukai.CategoricalPreliminaries.unitTransnatural_commShiftIso
#print axioms FourierMukai.CategoricalPreliminaries.existsUnique_unitTransnatural
#print axioms FourierMukai.CategoricalPreliminaries.unitTransnatural_rightAdjointCommShift
#print axioms FourierMukai.CategoricalPreliminaries.counitTransnatural_commShiftIso
#print axioms FourierMukai.CategoricalPreliminaries.counitTransnatural_leftAdjointCommShift
-- GL26 Lemma B.5(1), Lemma B.10(1) for left adjoints
-- (`FourierMukai/CategoricalPreliminaries/TwoCategory/Transadjunction.lean`); the remark after
-- Lemma C.1, the action of `Aut(F)`
-- (`FourierMukai/CategoricalPreliminaries/Mates/AdjunctionUnits.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Trans.existsUnique_isTransAdjunction_left
#print axioms
    FourierMukai.CategoricalPreliminaries.Trans.isRightAdjoint_iff_exists_isTransAdjunction
#print axioms FourierMukai.CategoricalPreliminaries.isTriangulated_leftAdjoint_and_isTrinatural
#print axioms FourierMukai.CategoricalPreliminaries.existsUnique_counitTransnatural
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twistLeft
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twistLeft_trans
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.existsUnique_twistLeft_eq
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twist_twistLeft
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.twistLeft
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.twist_twistLeft
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.conjugateAutMulEquiv
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.exists_mulEquiv_aut_conjugateEquiv
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.existsUnique_aut_smul_eq
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.existsUnique_autOp_smul_eq
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.exists_mulAction_aut_existsUnique_smul_eq
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.exists_mulAction_autOp_existsUnique_smul_eq
#print axioms
    FourierMukai.CategoricalPreliminaries.Bicategorical.exists_mulAction_aut_autOp_smulCommClass
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.nonempty_iso_triangle_unit_and_counit
#print axioms FourierMukai.CategoricalPreliminaries.not_isIso_grpCatAdj_unit_app_pEmpty
#print axioms FourierMukai.CategoricalPreliminaries.exists_isIso_not_isIso_mate
-- GL26 Definition B.8: `Triang` is strict and a 2-subcategory of `Trans`
-- (`FourierMukai/CategoricalPreliminaries/TwoCategory/Triangulated.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Triang.instStrict
#print axioms FourierMukai.CategoricalPreliminaries.Triang.toTrans
#print axioms FourierMukai.CategoricalPreliminaries.Triang.toTrans_map₂_bijective
-- GL26 Definition B.8, the 2-functor to the printed `Trans`; Lemma B.10 and Lemma B.5 in the
-- 2-categories (`…/TwoCategory/Triangulated.lean`, `…/TwoCategory/Translation.lean`,
-- `ForMathlib/CategoryTheory/Shift/CommShift.lean`, `ForMathlib/CategoryTheory/Bicategory/`):
#print axioms CategoryTheory.Functor.CommShift.ext
#print axioms CategoryTheory.Functor.CommShift.isoAdd'_left_injective
#print axioms CategoryTheory.Functor.CommShift.ext_of_one
#print axioms CategoryTheory.Functor.CommShift.equivOfOne
#print axioms CategoryTheory.Functor.isTriangulated_ofOne_iff
#print axioms FourierMukai.CategoricalPreliminaries.Trinatural.ofIsTrinatural
#print axioms FourierMukai.CategoricalPreliminaries.Triang.Hom.ofOne_commShiftIso_one
#print axioms
    FourierMukai.CategoricalPreliminaries.commShift_eq_leftAdjointCommShift_of_isTrinatural_counit
#print axioms CategoryTheory.StrictPseudofunctor.ext_of_toPrelaxFunctor
#print axioms CategoryTheory.Bicategory.InducedBicategory.eqToHom_comp_comp_eqToHom_hom
#print axioms FourierMukai.CategoricalPreliminaries.isLeftAdjoint_iff_exists_isTrinatural
#print axioms FourierMukai.CategoricalPreliminaries.isRightAdjoint_iff_exists_isTrinatural
#print axioms FourierMukai.CategoricalPreliminaries.Triang.toCatWithTranslation
#print axioms FourierMukai.CategoricalPreliminaries.Triang.toCatWithTranslation_comp_toTrans
#print axioms FourierMukai.CategoricalPreliminaries.Triang.toCatWithTranslation_map_injective
#print axioms FourierMukai.CategoricalPreliminaries.Triang.toCatWithTranslation_map₂_bijective
-- GL26 Appendix B, introduction: neither containment is full on 1-morphisms
-- (`…/TwoCategory/Fullness.lean`):
#print axioms
    FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.exists_forall_isEmpty_forget_map_iso
#print axioms
    FourierMukai.CategoricalPreliminaries.Triang.exists_forall_isEmpty_toCatWithTranslation_map_iso
#print axioms FourierMukai.CategoricalPreliminaries.Triang.Hom.rightAdjoint
#print axioms FourierMukai.CategoricalPreliminaries.Triang.Hom.leftAdjoint
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isAdjunctionInTriang_rightAdjoint
#print axioms FourierMukai.CategoricalPreliminaries.Triang.eq_rightAdjoint_of_isAdjunctionInTriang
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isLeftAdjoint_iff
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isAdjunctionInTriang_leftAdjoint
#print axioms FourierMukai.CategoricalPreliminaries.Triang.eq_leftAdjoint_of_isAdjunctionInTriang
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isRightAdjoint_iff
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isEquivalence_iff_exists_triequivalence
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.Transadjunction.toCat
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isLeftAdjoint_iff
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isRightAdjoint_iff
#print axioms
    FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence
-- Non-vacuity: the identity of a triangulated category, and of a category with translation,
-- has both adjoints and is an equivalence in the 2-category.
example (X : FourierMukai.CategoricalPreliminaries.Triang.TriangCat.{0, 1}) :
    CategoryTheory.Bicategory.IsLeftAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      CategoryTheory.Bicategory.IsRightAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      ∃ e : FourierMukai.CategoricalPreliminaries.Triang.Triequivalence X X, e.hom =
        CategoryTheory.CategoryStruct.id X :=
  ⟨(FourierMukai.CategoricalPreliminaries.Triang.isLeftAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsLeftAdjoint),
    (FourierMukai.CategoricalPreliminaries.Triang.isRightAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsRightAdjoint),
    (FourierMukai.CategoricalPreliminaries.Triang.isEquivalence_iff_exists_triequivalence _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence)⟩
example (X : FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.{0, 1}) :
    CategoryTheory.Bicategory.IsLeftAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      CategoryTheory.Bicategory.IsRightAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      ∃ e : FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.Transequivalence X X,
        e.hom = CategoryTheory.CategoryStruct.id X :=
  ⟨(FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isLeftAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsLeftAdjoint),
    (FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isRightAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsRightAdjoint),
    (FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence)⟩
-- GL26 Definition B.1(1), Lemma B.2 with autoequivalences
-- (`FourierMukai/CategoricalPreliminaries/TwoCategory/Translation.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.instBicategory
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.instStrict
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.forget
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.forget_map₂_injective
#print axioms
    FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.existsUnique_twoCellData
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.adjunctionMk
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.adjunctionHom
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.isAdjunctionInTrans_iff
#print axioms FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.areMates_tfae
#print axioms
    FourierMukai.CategoricalPreliminaries.Trans.CatWithTranslation.existsUnique_isAdjunctionInTrans
#print axioms FourierMukai.CategoricalPreliminaries.isTrinatural_iff
#print axioms FourierMukai.CategoricalPreliminaries.isTrinaturalTriangulated_iff
#print axioms FourierMukai.CategoricalPreliminaries.isTrinatural_tfae
#print axioms FourierMukai.CategoricalPreliminaries.natTransCommShift_of_one
#print axioms FourierMukai.CategoricalPreliminaries.isTriangulated_rightAdjoint_and_isTrinatural
#print axioms
    FourierMukai.CategoricalPreliminaries.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit
#print axioms FourierMukai.CategoricalPreliminaries.commShiftIso_inv_eq_mate_of_isTrinatural_unit
#print axioms FourierMukai.CategoricalPreliminaries.isEquivalence_iff_exists_isTrinatural

-- Change of the generator and the `t`-structure of weak approximation data
-- (`WeakApproximability/GeneratorChange.lean`, `WeakApproximability/TStructureEquivalence.lean`)
#print axioms FourierMukai.WeakApproximability.envelope_le_envelope_of_mem
#print axioms FourierMukai.WeakApproximability.triangEnvelope_le_boundedEnvelope
#print axioms FourierMukai.WeakApproximability.triangEnvelope_le_homVanishesBelow
#print axioms FourierMukai.WeakApproximability.exists_changeGenerator
#print axioms FourierMukai.WeakApproximability.WeakApproximationData.rebaseTStructure
#print axioms FourierMukai.WeakApproximability.coprod_shiftTail_shift
-- Neeman's preferred equivalence class (`PreferredEquivalence/PreferredClass.lean`)
#print axioms FourierMukai.PreferredEquivalence.tStructureEquivalent_refl
#print axioms FourierMukai.PreferredEquivalence.tStructureEquivalent_symm
#print axioms FourierMukai.PreferredEquivalence.tStructureEquivalent_trans
#print axioms FourierMukai.PreferredEquivalence.inPreferredClass_of_compactlyGenerated
#print axioms
    FourierMukai.PreferredEquivalence.tStructureEquivalent_of_isClassicalGeneratorOnCompacts
-- The `t`-structure compactly generated by the generator of weak approximation data:
#print axioms FourierMukai.WeakApproximability.compactTStructure_le_zero
#print axioms FourierMukai.WeakApproximability.le_of_forall_hom_shift_neg_eq_zero
#print axioms FourierMukai.WeakApproximability.ge_of_hom_vanishing
#print axioms FourierMukai.WeakApproximability.inPreferredClass_of_weakApproximationData
#print axioms FourierMukai.WeakApproximability.Recollement.gluedTStructure
#print axioms FourierMukai.WeakApproximability.exists_weakApproximationData_at_compactlyGenerated
-- Direct sums indexed by a universe `w` independent of the Hom universe
-- (`FourierMukai/WeakApproximability/{Compactness,Transport,PreferredClassTransport}.lean`):
#print axioms FourierMukai.WeakApproximability.isCompactAb_functor_obj_iff
#print axioms FourierMukai.WeakApproximability.isCompactAb_iff_preservesColimitsOfShape
#print axioms FourierMukai.WeakApproximability.isWeaklyApproximable_iff_of_equivalence
#print axioms FourierMukai.WeakApproximability.isZeroDetecting_functor_obj_iff
#print axioms FourierMukai.WeakApproximability.Recollement.transport
#print axioms FourierMukai.WeakApproximability.inPreferredClass_transport
#print axioms FourierMukai.WeakApproximability.inPreferredClass_transport_symm
#print axioms FourierMukai.WeakApproximability.ZeroSubcategory.isWeaklyApproximable
#print axioms FourierMukai.WeakApproximability.ZeroSubcategory.isZero
#print axioms FourierMukai.WeakApproximability.ZeroSubcategory.mem_distTriang
-- Seidel–Thomas, Proposition 2.10 (the twist along a spherical object),
-- `FourierMukai/Examples/SphericalTwist/`
#print axioms FourierMukai.Examples.SphericalTwist.exists_dual_family
#print axioms FourierMukai.Examples.SphericalTwist.bijective_comp_of_iso
#print axioms FourierMukai.Examples.SphericalTwist.hom_shift_neg_one_eq_zero
#print axioms FourierMukai.Examples.SphericalTwist.hom_eq_zero_of_distTriang
#print axioms FourierMukai.Examples.SphericalTwist.isIso_of_spanning
#print axioms FourierMukai.Examples.SphericalTwist.isEquivalence_of_spanning
#print axioms FourierMukai.Examples.SphericalTwist.EvaluationData.exists_iso_twist
#print axioms FourierMukai.Examples.SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily
#print axioms FourierMukai.Examples.SphericalTwist.isIso_shift_of_ne_zero
#print axioms FourierMukai.Examples.SphericalTwist.shiftHom_ne_zero
#print axioms FourierMukai.Examples.SphericalTwist.exists_comp_shiftHom
#print axioms FourierMukai.Examples.SphericalTwist.exists_shiftHom_comp
#print axioms FourierMukai.Examples.SphericalTwist.hom_shift_eq_zero
#print axioms FourierMukai.Examples.SphericalTwist.isSphericalFamily_shift
#print axioms FourierMukai.Examples.SphericalTwist.isEquivalence_twist
#print axioms FourierMukai.Examples.SphericalTwist.isEquivalence_twist_of_linear
#print axioms FourierMukai.Examples.SphericalTwist.existsUnique_desc_of_isColimit
-- General results at Mathlib's paths (`FourierMukai/ForMathlib/`):
#print axioms CategoryTheory.Triangulated.TStructure.triangEnvelope_cohomology
#print axioms CategoryTheory.Triangulated.TStructure.triangEnvelope_singleton_cohomology
#print axioms CategoryTheory.Subobject.eq_top_of_forall_imageSubobject_comp_le
#print axioms HomologicalComplex.factors_subobjectSpan
#print axioms HomologicalComplex.subobjectSpan_mono
#print axioms AlgebraicGeometry.Scheme.isLocalization_appTop_fromSpecStalk
#print axioms AlgebraicGeometry.Scheme.exists_isLocalization_appTop_of_isPullback_fromSpecStalk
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
#print axioms DirectSum.of_smul_of_apply
#print axioms DirectSum.gradedSMul_moduleOfCommute
#print axioms DirectSum.exists_finset_span_of_eq
#print axioms DirectSum.exists_finset_span_eq_range
#print axioms DirectSum.exists_finset_span_eq_top_of_ker_le_range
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
#print axioms CochainComplex.isKProjective_mappingCone
#print axioms HomotopyCategory.isColimitCoproductCofan
#print axioms DerivedCategory.isColimitCoproductCofan
#print axioms DerivedCategory.hasCoproduct_of_kProjectiveResolution
#print axioms CategoryTheory.Limits.Telescope.splitting
#print axioms CochainComplex.isKProjective_colimit_of_splitMono
-- The top degree of a bounded above object ([Lan26k, Definition 3.1])
#print axioms DerivedCategory.sup
#print axioms DerivedCategory.isGreatest_sup
#print axioms DerivedCategory.isLE_iff_sup_le
#print axioms CategoryTheory.ShortComplex.ShortExact.isZero_map_single_X₃_of_isIso
#print axioms CategoryTheory.ShortComplex.ShortExact.nonempty_map_single_X₃_iso_of_eq_zero
#print axioms ModuleCat.isZero_map_single_quotSMulTop_of_isIso_nsmul
#print axioms ModuleCat.nonempty_map_single_quotSMulTop_iso_of_nsmul_eq_zero
#print axioms ModuleCat.nonempty_restrictScalars_self_iso_quotSMulTop
#print axioms RingHom.ker_eq_span_natCast_of_zmodEquiv
#print axioms AlgebraicGeometry.Scheme.intRingEquivΓTerminal
#print axioms AlgebraicGeometry.isClosedImmersion_terminal_from_spec_zmod
#print axioms AlgebraicGeometry.isIntegral_terminal
#print axioms AlgebraicGeometry.isNoetherian_terminal
#print axioms AlgebraicGeometry.topologicalKrullDim_terminal
#print axioms CategoryTheory.Iso.nsmul_id_eq_zero_iff
#print axioms CategoryTheory.Iso.isIso_nsmul_id_iff
#print axioms CategoryTheory.Functor.nsmul_id_obj_eq_zero_of_natCast_eq_zero
#print axioms CategoryTheory.Functor.isIso_nsmul_id_obj_of_isUnit_natCast
#print axioms CategoryTheory.ObjectProperty.inverseImageιEquivalence
-- Used by Lan26k Lemma 6.14 (`ForMathlib/Topology/JacobsonSpace.lean`):
#print axioms JacobsonSpace.eq_of_forall_exists_isOpen
-- Lan26k Remark 2.3 (`ForMathlib/Topology/Sober.lean`):
#print axioms IsGenericPoint.eq_of_mem_irreducibleComponents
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

-- LP26 Remarks 3.2(1), 4.9 and 5.1.
#print axioms FourierMukai.WeakApproximability.exists_distTriang_cones_comp
#print axioms FourierMukai.WeakApproximability.GluingSetup.nonempty_pLift_of_envelope
#print axioms FourierMukai.WeakApproximability.GluingSetup.exists_distTriang_of_stages
#print axioms FourierMukai.WeakApproximability.exists_distTriang_envelope_le_neg_one_of_le

-- LP26 Setup 4.4: the conclusions of Lemma 4.3(2)–(3) and the non-vacuity of the setup.
#print axioms FourierMukai.WeakApproximability.WeakApproximationData.monoBound
#print axioms FourierMukai.WeakApproximability.isZeroDetecting_of_retract
#print axioms FourierMukai.WeakApproximability.isZeroDetecting_shift
#print axioms FourierMukai.WeakApproximability.isZeroDetecting_leftAdjoint_obj
#print axioms FourierMukai.WeakApproximability.GluingSetup.G_compact
#print axioms FourierMukai.WeakApproximability.GluingSetup.G_isZeroDetecting
#print axioms FourierMukai.WeakApproximability.GluingSetup.tD_le_zero_eq_coprod

-- LP26 Definition 2.1 as a predicate on the triple, its monotonicity in the bound, and its
-- non-vacuity; Setup 4.4's positive bound.
#print axioms FourierMukai.WeakApproximability.IsWeakApproximationData.mono
#print axioms FourierMukai.WeakApproximability.WeakApproximationData.isWeakApproximationData_of_eq
#print axioms FourierMukai.WeakApproximability.ZeroSubcategory.isWeakApproximationData
#print axioms FourierMukai.WeakApproximability.GluingSetup.A_pos
#print axioms CategoryTheory.Adjunction.mateUnitCounitSquares
#print axioms CategoryTheory.Adjunction.rightAdjointUniq_ofNatIsoLeft_hom
#print axioms CochainComplex.exists_compatible_lifts
#print axioms CochainComplex.toCocycle_injective
#print axioms DerivedCategory.mono_homologyFunctor_map_hom₃
#print axioms CategoryTheory.ObjectProperty.exists_colimit_of_sequentialUnions
#print axioms CategoryTheory.ObjectProperty.liftCompιIso_hom_app
#print axioms CategoryTheory.ObjectProperty.liftCompιIso_inv_app
#print axioms CategoryTheory.ObjectProperty.sequentialUnions_of_monotone
#print axioms CategoryTheory.ObjectProperty.isLocalization_lift_ι_comp

-- Lan26l, Section 4: the operator of a unit of a bifunctor commuting with the shifts, and the
-- linear structure of the derived category of modules over an algebra.
#print axioms CategoryTheory.Functor.unitShiftedHomAction_naturality
#print axioms CategoryTheory.Functor.unitShiftedHomAction_shift
#print axioms CategoryTheory.Functor.unitShiftedHomAction_shift_of_even
#print axioms CategoryTheory.Functor.unitShiftedHomAction_add
#print axioms CategoryTheory.Functor.unitShiftedHomAction_smul
#print axioms CategoryTheory.ShiftedHom.map_conj_of_iso
#print axioms DerivedCategory.smul_eq_algebraMap_smul

-- Lan26l, Remark 4.3: the bar resolution of an adjunction ([Wei94, §8.6.12]).
#print axioms CategoryTheory.Adjunction.barD_comp_barD
#print axioms CategoryTheory.Adjunction.barComplex
#print axioms CategoryTheory.Adjunction.barAugmentation
#print axioms CategoryTheory.Adjunction.barHomotopyEquiv
#print axioms CategoryTheory.Adjunction.quasiIso_barAugmentation
#print axioms CategoryTheory.Adjunction.projective_barObj_succ
#print axioms CategoryTheory.Adjunction.mapBarUnit_comp_map_barD_succ
#print axioms ModuleCat.extendScalarsCompBaseChangeIso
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
#print axioms CategoryTheory.Pretriangulated.conj_distinguished
#print axioms CategoryTheory.Pretriangulated.exists_iso_obj₁_of_iso
#print axioms CategoryTheory.Pretriangulated.exists_iso_obj₃_of_section
#print axioms CategoryTheory.Pretriangulated.exists_distTriang_of_shift
#print axioms CategoryTheory.Pretriangulated.distinguished_of_biprod_iso
#print axioms CategoryTheory.Pretriangulated.comp_mor₃_eq_zero_of_forall_comp_mor₁
#print axioms CategoryTheory.ObjectProperty.exists_distTriang_homMk
#print axioms CategoryTheory.Adjunction.bijective_comp_unit_app_of_bijective_map
#print axioms CategoryTheory.Adjunction.bijective_comp_counit_app_of_bijective_map
#print axioms CategoryTheory.Linear.isIso_of_finrank_eq_one
#print axioms CategoryTheory.Functor.map_smul_id_comp_eq_smul
#print axioms CategoryTheory.Preadditive.exists_sum_comp_eq_comp
#print axioms CategoryTheory.Adjunction.barComplexMap
#print axioms ModuleCat.barResolutionMap
#print axioms ModuleCat.barResolutionObjMap_succ_mk
#print axioms ModuleCat.extendScalarsSquareMapComplex
#print axioms DerivedCategory.isoSingleFunctorOfHomologyIso_hom_naturality
#print axioms CategoryTheory.Pretriangulated.exact_comp_mor₃_map_of_counit
#print axioms CategoryTheory.ObjectProperty.finite_directSum_of_finiteTotalHom
#print axioms MvPolynomial.span_moduleOfCommute_eq_top_of_isScalarTower
#print axioms ModuleCat.tensorOverIso_hom_app_app_tmul
#print axioms ModuleCat.exact_torOneToTensor
#print axioms ModuleCat.free_barResolution_X
#print axioms SymmetricAlgebra.gradedSMul_moduleOfCommute
#print axioms CategoryTheory.ProjectiveResolution.isZero_leftDerived_obj_of_shortExact
#print axioms ModuleCat.quotientSpanSingletonShortComplex_shortExact
#print axioms Algebra.TensorProduct.ker_lmul'_eq_span_singleton_of_adjoin_eq_top
#print axioms Polynomial.X_tmul_one_sub_one_tmul_X_mem_nonZeroDivisors
#print axioms ModuleCat.tensoringLeft_map_mulLeftHom_comp_of_eq_extendScalarsTensorLeftIso
#print axioms ModuleCat.tensoringLeft_obj_map_smul_comp_of_eq_extendScalarsTensorLeftIso
#print axioms
    CategoryTheory.ProjectiveResolution.map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom_of_comp
#print axioms ModuleCat.preservesProjectiveObjects_extendScalars_comp_restrictScalars
#print axioms CategoryTheory.Functor.FullyFaithful.whiskeringLeft₃
#print axioms CategoryTheory.Functor.bifunctorComp₂₃Comparison
#print axioms CategoryTheory.Functor.bifunctorComp₁₂Comparison
#print axioms ModuleCat.extendScalarsPushoutIso
#print axioms TensorPower.isPushout_outerFactors_tail
#print axioms TensorPower.isPushout_outerFactors_map
#print axioms TensorPower.outerFactors_tmul_mul_tprod_cons_snoc
#print axioms ModuleCat.range_alternatingResolution_d_le
#print axioms ModuleCat.quasiIso_alternatingComplexπ
#print axioms CochainComplex.quasiIso_doubleToSingle
#print axioms HomologicalComplex.mapDoubleIso
#print axioms IsLocalRing.of_surjective_of_ker_nil
#print axioms CategoryTheory.Functor.bifunctorTransformIso_naturality
#print axioms CategoryTheory.Functor.kernelTransformHom_app
#print axioms CategoryTheory.Functor.instCommShiftKernelTransformHom
-- Additivity of the rank at a prime
#print axioms Module.finrank_eq_add_of_exact
#print axioms Module.rankAtStalk_eq_add_of_exact
-- Generators of the kernel of a map out of a quotient
#print axioms Ideal.span_range_eq_ker_of_ker_comp_eq
-- The part of degree zero of the exterior algebra; semilinear product and function-module maps
#print axioms Finset.card_le_of_forall_ncard_weight_le
#print axioms RingTheory.Sequence.exists_isRegular_forall_notMem_nonZeroDivisors
#print axioms IsLocalRing.ResidueField.linearEquivOfSurjective
#print axioms IsLocalRing.bettiNumber_residueField_of_sq_eq_bot
#print axioms PowerSeries.existsUnique_forall_X_pow_dvd_sub_partialProduct
#print axioms PowerSeries.coeff_partialProduct_mul_one_sub_X_nonneg
#print axioms GradedModule.rankSeries_tensorPiece
#print axioms IsLocalRing.deviation_adicCompletion
#print axioms ExteriorAlgebra.mem_exteriorPower_zero_iff
#print axioms ExteriorAlgebra.algebraMap_surjective_of_subsingleton
#print axioms Submodule.baseChange_induction
#print axioms HomologicalComplex.iCycles_injective
#print axioms Fin.snocLinearEquiv_single_zero
#print axioms RingHom.compLeftₛₗ
-- `FourierMukai/CategoricalPreliminaries/CompactObjects.lean`
#print axioms FourierMukai.CategoricalPreliminaries.factorsFinitelyOfSize_enlarge
#print axioms FourierMukai.CategoricalPreliminaries.small_nonzeroSupport
-- `FourierMukai/WeakApproximability/AisleClosure.lean`
#print axioms FourierMukai.WeakApproximability.coprod_shiftTail_le
-- `FourierMukai/WeakApproximability/HomVanishing.lean`
-- `FourierMukai/WeakApproximability/CompactAb.lean`
#print axioms FourierMukai.WeakApproximability.isCompactAb_of_fullyFaithful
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
#print axioms WellFounded.exists_forall_of_forall_exists
#print axioms CategoryTheory.ShortComplex.exists_f_eq_of_quasiIso
#print axioms HomologicalComplex.exists_d_eq_of_epi_of_quasiIso
#print axioms CategoryTheory.ShortComplex.exists_f_eq_sub_of_quasiIso

-- Example-Claim C.4 of [GL26]: general lemmas
-- (`FourierMukai/CategoricalPreliminaries/Mates/TwistedSum.lean`)
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twistedSum
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twistedSum_unit_comp
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twistedSum_counit_components
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.twistedShiftSum_counit_components
#print axioms FourierMukai.CategoricalPreliminaries.Adjunction.commShift_unipotent_hom
-- (`FourierMukai/CategoricalPreliminaries/TwoCategory/TriangulatedOfFunctor.lean`)
#print axioms FourierMukai.CategoricalPreliminaries.Triang.homOf_F
#print axioms FourierMukai.CategoricalPreliminaries.Triang.hom₂Of_τ
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isoOf_hom_τ
#print axioms FourierMukai.CategoricalPreliminaries.Triang.isoOf_inv_τ
#print axioms FourierMukai.CategoricalPreliminaries.Triang.adjunctionOf_unit_τ
-- (`FourierMukai/ForMathlib/Algebra/Homology/DerivedCategory/ResidueExtension.lean`)
#print axioms ModuleCat.projective_or_exists_retraction
#print axioms DerivedCategory.residueExtension
#print axioms DerivedCategory.residueExtension_ne_zero
#print axioms DerivedCategory.map_quotientPow_comp_residueExtension
#print axioms DerivedCategory.residueExtension_comp_map_quotientPow
#print axioms DerivedCategory.projective_or_nonempty_iso
#print axioms DerivedCategory.map_comp_residueExtension_eq_zero
#print axioms DerivedCategory.residueExtension_comp_map_eq_zero
-- (`FourierMukai/ForMathlib/CategoryTheory/Adjunction/Biprod.lean`)
#print axioms CategoryTheory.Adjunction.biprod
#print axioms CategoryTheory.Adjunction.commShift_biprod
#print axioms CategoryTheory.Adjunction.rightAdjointObjIsoBiprod
-- (`FourierMukai/ForMathlib/CategoryTheory/ExtendByZero.lean`)
#print axioms CategoryTheory.extendByZero_naturality
-- (`FourierMukai/ForMathlib/CategoryTheory/ObjectProperty/FiniteSums.lean`)
#print axioms CategoryTheory.ObjectProperty.idSumFactors_of_finiteSums
#print axioms CategoryTheory.ObjectProperty.finiteSums_indecomposable
-- (`FourierMukai/ForMathlib/CategoryTheory/ObjectProperty/LiftShift.lean`)
#print axioms CategoryTheory.ObjectProperty.commShift_preimage_whiskeringRight
-- (`FourierMukai/ForMathlib/CategoryTheory/Preadditive/BinaryBicone.lean`)
#print axioms CategoryTheory.Limits.BinaryBicone.isoOfIsBilimit_hom_fst
#print axioms CategoryTheory.Limits.BinaryBicone.isoOfIsBilimit_hom_snd
#print axioms CategoryTheory.Limits.BinaryBicone.commShift_isoOfIsBilimit_hom
-- (`FourierMukai/ForMathlib/CategoryTheory/Preadditive/IdSumFactors.lean`)
#print axioms CategoryTheory.NatTrans.ofIdSumFactors
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/ConjugateByEquivalence.lean`)
#print axioms CategoryTheory.Equivalence.exists_natTrans_shift_notMem
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/ExtendByZero.lean`)
#print axioms CategoryTheory.exists_natTrans_shift_one
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/ExtendFamily.lean`)
#print axioms CategoryTheory.NatTrans.ofShiftClosure
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/MapShiftInverse.lean`)
#print axioms CategoryTheory.Functor.map_shiftFunctorCompIsoId_inv_comp_shift
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/SignedShift.lean`)
#print axioms CategoryTheory.shift_app_eq_neg_app_shift
#print axioms CategoryTheory.shiftFunctorCompIsoId_inv_app_comp_shift
#print axioms CategoryTheory.shiftFunctorSignedCommShift
#print axioms CategoryTheory.isTriangulated_shiftFunctor
#print axioms CategoryTheory.commShift_shiftAdjunction
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/SignedShiftComparison.lean`)
#print axioms CategoryTheory.Functor.commShift_commShiftIso_hom
#print axioms CategoryTheory.Functor.commShift_flipObjShiftIso
-- (`FourierMukai/ForMathlib/RingTheory/DiscreteValuationRing/HomQuotientPow.lean`)
#print axioms IsDiscreteValuationRing.length_linearMap_quotient_pow'
#print axioms IsDiscreteValuationRing.length_linearMap_quotient_pow
#print axioms IsDiscreteValuationRing.exists_mulPow_comp_eq
#print axioms IsDiscreteValuationRing.exists_comp_quotPow_eq
-- General lemmas for [Lan26l] §2.6 and Lemma 3.1
-- (`FourierMukai/ForMathlib/Algebra/Category/ModuleCat/RestrictScalars.lean`):
#print axioms ModuleCat.restrictScalarsSelfIsoQuotientKer
#print axioms ModuleCat.finite_restrictScalars_of_ringEquiv
-- (`FourierMukai/ForMathlib/Algebra/Homology/ProjectiveResolutionOfQuasiIso.lean`):
#print axioms CochainComplex.restrictionToSingle₀
#print axioms CochainComplex.restrictionToSingle₀_f_zero
#print axioms CochainComplex.exactAt_restriction_embeddingDownNat_succ
#print axioms CochainComplex.exact_of_quasiIso_single
#print axioms CochainComplex.epi_f_zero_of_quasiIso_single
#print axioms CochainComplex.quasiIsoAt_restrictionToSingle₀_zero
#print axioms CochainComplex.quasiIso_restrictionToSingle₀
#print axioms CochainComplex.projectiveResolutionOfQuasiIso
#print axioms CochainComplex.projectiveResolutionOfQuasiIso_complex
-- (`FourierMukai/ForMathlib/Algebra/Homology/ShortComplex/ModuleCatHomology.lean`):
#print axioms CategoryTheory.ShortComplex.annihilator_X₂_le_annihilator_homology
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/Modules/Sheaf.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.globalSections
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/Noetherian.lean`):
#print axioms AlgebraicGeometry.isNoetherianRing_of_isOpenImmersion_spec
#print axioms AlgebraicGeometry.Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/Modules/ResidueField.lean`):
#print axioms AlgebraicGeometry.Scheme.fromSpecResidueField_preimage_eq_top
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/ResidueField.lean`):
#print axioms AlgebraicGeometry.Scheme.fromSpecResidueField_eq
#print axioms AlgebraicGeometry.Scheme.isClosedImmersion_fromSpecResidueField
#print axioms AlgebraicGeometry.Scheme.Modules.instIsPrimeAsIdealSpec
#print axioms AlgebraicGeometry.toResidueFieldOfIsOpenImmersion
#print axioms AlgebraicGeometry.specMap_toResidueFieldOfIsOpenImmersion_comp
#print axioms AlgebraicGeometry.specMap_toResidueFieldOfIsOpenImmersion_comp_assoc
#print axioms AlgebraicGeometry.ker_toResidueFieldOfIsOpenImmersion
#print axioms AlgebraicGeometry.toResidueFieldOfIsOpenImmersion_surjective
#print axioms AlgebraicGeometry.localizationAtPrimeStalkRingEquiv
#print axioms AlgebraicGeometry.toResidueFieldOfIsOpenImmersion_eq
-- (`FourierMukai/ForMathlib/RingTheory/Annihilator.lean`):
#print axioms Ideal.map_algebraMap_le_annihilator_localizedModule
#print axioms Module.annihilator_le_annihilator_linearMap
-- (`FourierMukai/ForMathlib/RingTheory/LocalRing/FreeOfExt.lean`), [AJS23, Lemma 2.2]:
#print axioms ModuleCat.subsingleton_ext_one_iff_of_surjective
#print axioms Module.free_of_subsingleton_ext_residueField
#print axioms Module.subsingleton_ext_localizedModule_residueField
#print axioms Module.mem_freeLocus_of_subsingleton_ext_residueField
-- (`FourierMukai/ForMathlib/RingTheory/LocalRing/LengthRestrictScalars.lean`):
#print axioms Module.length_eq_length_residueField_mul_of_isFiniteLength
#print axioms Module.length_eq_length_residueField_mul
#print axioms Module.finrank_eq_finrank_residueField_mul
#print axioms Module.finrank_eq_finrank_residueField_mul_of_linearEquiv
#print axioms Module.finite_of_linearEquiv_of_length_ne_top
#print axioms CategoryTheory.Functor.eq_biprodDesc
#print axioms CategoryTheory.MorphismProperty.presheaf_of_forall_exists_comp_eq_iff
#print axioms SheafOfModules.homOfEq_eq
-- Noetherian schemes; adjoint equivalences; the unit and counit of mates
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/Noetherian.lean`,
-- `FourierMukai/ForMathlib/CategoryTheory/Adjunction/`)
#print axioms AlgebraicGeometry.IsNoetherian.of_iso
#print axioms CategoryTheory.Adjunction.isEquivalence_left_iff
#print axioms CategoryTheory.Adjunction.MateUnitCounitSquares.prop_map_unit_app_iff
#print axioms CategoryTheory.Adjunction.MateUnitCounitSquares.prop_map_counit_app_iff
-- Objects which dualize the morphisms into another object, and Serre duality under equivalences
-- ([Lan26k, Lemmas 2.5 and 2.8])
#print axioms CategoryTheory.IsHomDualizing.map
#print axioms CategoryTheory.IsHomDualizing.of_iso
#print axioms CategoryTheory.IsHomDualizing.of_corepresentable
#print axioms CategoryTheory.IsHomDualizing.bijective_dual
#print axioms CategoryTheory.exists_dual_bijective_of_isHomDualizing
#print axioms CategoryTheory.IsSerreTrace.isIso_compare
#print axioms CategoryTheory.IsSerreTrace.compareIso
#print axioms SymmetricAlgebra.finite_moduleOfCommute_of_mvPolynomial
#print axioms DirectSum.lmap_homogeneousEnd
#print axioms CochainComplex.HomComplex.Cocycle.equivHomShift_symm_f
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/OpenImmersionSpec.lean`):
#print axioms CommRingCat.flat_of_isOpenImmersion_specMap
#print axioms CommRingCat.isOpenImmersion_specMap_of_comp_eq
#print axioms CommRingCat.epi_of_isOpenImmersion_specMap
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/OpenImmersionStalk.lean`):
#print axioms AlgebraicGeometry.IsOpenImmersion.nonempty_stalk_ringEquiv
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/SectionsAlgebra.lean`):
#print axioms AlgebraicGeometry.Scheme.sectionsAlgebra
#print axioms AlgebraicGeometry.Scheme.isScalarTower_sectionsAlgebra
#print axioms AlgebraicGeometry.Scheme.flat_sectionsAlgebra
-- (`FourierMukai/ForMathlib/Algebra/Category/ModuleCat/RestrictScalarsSquare.lean`):
#print axioms ModuleCat.restrictScalarsSquareMap
#print axioms ModuleCat.restrictScalarsSquareMap_apply
-- (`FourierMukai/ForMathlib/Algebra/Module/LocalizedModule/ExistsSMulMemRange.lean`):
#print axioms IsLocalizedModule.exists_smul_mem_range
-- (`FourierMukai/ForMathlib/LinearAlgebra/SymmetricAlgebra/HomogeneousSpan.lean`):
#print axioms SymmetricAlgebra.homogeneousSpan
#print axioms SymmetricAlgebra.homogeneousSpan_le_iff
#print axioms SymmetricAlgebra.homogeneousSpanSum
#print axioms SymmetricAlgebra.mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.of_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.of_generator_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.ι_smul_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.smul_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.exists_homogeneous_span_eq_top
-- (`FourierMukai/ForMathlib/RingTheory/Localization/TensorProductAway.lean`):
#print axioms IsLocalization.Away.tensorProduct_map
-- (`FourierMukai/ForMathlib/RingTheory/FiniteType.lean`):
#print axioms Algebra.FiniteType.exists_finset_subset_adjoin_eq_top
-- Bounded complexes with cohomology in a Serre class ([Lan26k, Lemma 4.2])
#print axioms CochainComplex.exists_quasiIso_forall_prop_X
-- Morphisms into a complex whose cohomology objects have no higher extensions ([Lan26k, Lemma 4.1])
#print axioms DerivedCategory.nonempty_hom_shift_equiv
#print axioms PrimeSpectrum.not_isClosed_of_forall_eq_zero
-- Lan26k Lemmas 6.7 and 6.8 (`ForMathlib/CategoryTheory/Triangulated/OrthogonalDecomposition/`):
#print axioms CategoryTheory.ObjectProperty.isOrthogonalDecomposition_essImage
#print axioms CategoryTheory.Pretriangulated.isIndecomposable_of_exists_hom_ne_zero
-- Lan26k Lemmas 6.9 and 6.10, the abstract parts:
#print axioms CategoryTheory.Functor.isEquivalence_pi'_lift
#print axioms CategoryTheory.Adjunction.isIso_counit_app_of_isEquivalence_pi'
#print axioms ModuleCat.exists_hom_ne_zero_of_isField
#print axioms FourierMukai.BaseChange.FMCube.TensorPullPushData.nonempty_restrictTransform_iso
-- (`FourierMukai/ForMathlib/Algebra/Homology/DerivedCategory/ExtOfIso.lean`):
#print axioms CategoryTheory.Abelian.Ext.linearEquivOfIso
#print axioms CategoryTheory.Abelian.Ext.linearEquivOfIso_hom
-- (`FourierMukai/ForMathlib/Algebra/Module/EquivOfSMul.lean`):
#print axioms LinearEquiv.ofSMulComm
#print axioms LinearEquiv.ofSMulComm_apply
-- (`FourierMukai/ForMathlib/CategoryTheory/Adjunction/MatesHomEquiv.lean`):
#print axioms CategoryTheory.Adjunction.leftAdjointUniq_inv_app_comp_map_counit
#print axioms CategoryTheory.Adjunction.map_homEquiv_comp_mateEquiv_app
-- (`FourierMukai/ForMathlib/CategoryTheory/Shift/AdjunctionHomEquiv.lean`):
#print axioms CategoryTheory.Adjunction.homEquiv_comp_map_comp_commShiftIso
-- (`FourierMukai/ForMathlib/Algebra/Module/EquivArrowCongr.lean`):
#print axioms LinearEquiv.apply_arrowCongr_arrowCongr_symm
-- (`FourierMukai/ForMathlib/Algebra/Module/LocalizedModule/OfTensorProductEquiv.lean`):
#print axioms LinearEquiv.compMkOne_apply
#print axioms LinearEquiv.compMkOne_smul
#print axioms LinearEquiv.compMkOne_baseChange_trans
#print axioms IsLocalizedModule.powers_of_tensorProduct_linearEquiv
-- Categorical lemmas for [GL26b] Section 4 (`ForMathlib/CategoryTheory/`):
#print axioms CategoryTheory.ObjectProperty.isoOfHomEquiv
#print axioms CategoryTheory.ObjectProperty.comp_isoOfHomEquiv_hom
#print axioms CategoryTheory.Functor.comp_map_eq_of_squares
#print axioms CategoryTheory.Functor.isoOfIsoCompEquivalence
-- [GL26] Example 2.1, second claim ([Nee92, Theorem 1.1, Lemma 1.2]): the results on Mathlib alone
#print axioms CategoryTheory.ExactPairing.isZero_obj_of_map_coevaluation_eq_zero
#print axioms CategoryTheory.ExactPairing.map_eq_zero_of_comp_coevaluation_eq_zero
#print axioms CategoryTheory.Triangulated.killedBy_shift
#print axioms CategoryTheory.Triangulated.killedBy_ext₂
#print axioms CategoryTheory.Triangulated.triangEnvelope_le_killedBy
#print axioms CategoryTheory.Triangulated.exists_comp_map_smul_eq_zero
#print axioms Ideal.exists_mem_mk_mem_nonZeroDivisors
#print axioms Ideal.exists_forall_mul_mem_of_le_comap_map
#print axioms Ideal.pow_le_of_mul_le
#print axioms Ideal.exists_not_le_of_radical
#print axioms Ideal.exists_not_le_comap
#print axioms Ideal.exists_eq_top_of_forall_prime
#print axioms TopologicalSpace.NoetherianSpace.finite_setOf_isClosed_singleton_notMem
#print axioms AlgebraicGeometry.exists_isPullback_specMap_of_fromSpecResidueField
#print axioms MvPolynomial.finite_moduleOfCommute_of_surjective
-- [GL26, Lemma 7.6]: the Hom-bijections of an adjunction in a bicategory
-- (`FourierMukai/ForMathlib/CategoryTheory/Bicategory/Adjunction/HomEquiv.lean`)
#print axioms CategoryTheory.Bicategory.Adjunction.comp_homEquiv₁
#print axioms CategoryTheory.Bicategory.Adjunction.comp_homEquiv₂
#print axioms FourierMukai.CategoricalPreliminaries.Bicategorical.conjugateEquiv_comp_eq
#print axioms FourierMukai.CategoricalPreliminaries.conjugateEquiv_comp_eq_matesHom
-- [GL26, Lemma 2.13]: given composition isomorphisms of the direct images
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.toPullPushDataOfPushComp
#print axioms FourierMukai.CategoricalPreliminaries.PullPseudofunctor.Restriction.pushIso_assoc
-- General lemmas on categories and modules
#print axioms DerivedCategory.isZero_homology_singleFunctor_obj_of_ne
#print axioms CochainComplex.truncGEXIsoCokernel
#print axioms Submodule.bijective_smul_submoduleOf
#print axioms CategoryTheory.Limits.isIso_map_sigmaDesc_of_isZero
#print axioms CategoryTheory.MonoidalClosed.retractTensorIhom
#print axioms CategoryTheory.MonoidalLinear.of_smul_id
#print axioms CategoryTheory.MonoidalLinear.isZero_tensorObj_of_smul_id_left_eq_zero
#print axioms CategoryTheory.MonoidalLinear.isZero_tensorObj_of_smul_id_right_eq_zero
#print axioms CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isIdempotentComplete
#print axioms CategoryTheory.Functor.instIsStableUnderRetractsKernel
#print axioms CategoryTheory.Functor.instIsClosedUnderColimitsOfShapeKernel
#print axioms CategoryTheory.Subfunctor.isPullback_of_range_eq_preimage
#print axioms Module.Injective.exists_pow_smul_smul_sub_eq_zero
-- Categories whose objects are zero (`FourierMukai/ForMathlib/CategoryTheory/Functor/IsZero.lean`)
#print axioms CategoryTheory.Functor.isEquivalence_of_forall_isZero
#print axioms CategoryTheory.Functor.isEquivalence_iff_of_forall_isZero_obj
-- The ring ℤ[√-3] ([Lan26g, Example 8.5], `FourierMukai/Examples/ArithmeticConic/Ring.lean`)
#print axioms FourierMukai.Examples.ArithmeticConic.eqn_mem_sq_iff
#print axioms FourierMukai.Examples.ArithmeticConic.eq_primeTwo_of_two_mem
#print axioms FourierMukai.Examples.ArithmeticConic.natCard_quotient_primeTwo
#print axioms FourierMukai.Examples.ArithmeticConic.natCard_quotient_span_five
-- The coordinate rings of a parabola and of a hyperbola
#print axioms MvPolynomial.quotientParabolaEquiv
#print axioms MvPolynomial.quotientHyperbolaEquiv
-- The transpose of an isomorphism along an adjunction
#print axioms CategoryTheory.Adjunction.isIso_unit_app_comp_map_of_isIso

-- Noetherian schemes; adjoint equivalences; the unit and counit of mates
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/Noetherian.lean`,
-- `FourierMukai/ForMathlib/CategoryTheory/Adjunction/`)

-- `FourierMukai/ForMathlib/LinearAlgebra/Basis/Kernel.lean`
#print axioms Module.Basis.exists_basis_of_map_eq_sub
-- `FourierMukai/ForMathlib/CategoryTheory/Functor/MapBijective.lean`
#print axioms CategoryTheory.Functor.map_bijective_congr
#print axioms CategoryTheory.Adjunction.map_bijective_of_isIso_unit
-- `FourierMukai/ForMathlib/CategoryTheory/Adjunction/RestrictConjugate.lean`
#print axioms CategoryTheory.Adjunction.conjugateEquiv_restrictFullyFaithful_comp
-- `FourierMukai/ForMathlib/CategoryTheory/Adjunction/UnitIso.lean`
#print axioms CategoryTheory.Adjunction.isIso_map_unit_iff_of_mates
#print axioms CategoryTheory.Adjunction.isIso_map_counit_iff_of_mates
#print axioms CategoryTheory.Adjunction.isIso_map_unit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_unit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_map_counit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_counit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_map_unit_counit_iff_of_mates_ofNatIso
-- `FourierMukai/ForMathlib/CategoryTheory/Adjunction/Opposites.lean`
#print axioms CategoryTheory.Functor.adjunctionLeftOp
-- `Spec k[ε]` over `Spec k`, `FourierMukai/Examples/DualNumberSpectrum.lean`
#print axioms FourierMukai.Examples.instIsFiniteDualNumberHom
-- `FourierMukai/ForMathlib/CategoryTheory/Limits/PullbackComp.lean`
#print axioms CategoryTheory.Limits.pullback.isPullback_mapOfComp
-- `FourierMukai/ForMathlib/Algebra/TrivSqZeroExt/Finite.lean`
#print axioms TrivSqZeroExt.instModuleFinite
#print axioms DualNumber.instIsNoetherianRing
-- `FourierMukai/ForMathlib/CategoryTheory/Triangulated/Generators.lean`
#print axioms CategoryTheory.ObjectProperty.prop_of_triangEnvelope_singleton_eq
-- `FourierMukai/WeakApproximability/GeneratorBridge.lean`
#print axioms FourierMukai.WeakApproximability.rightOrthogonal_shiftClosure_singleton_iff
-- `FourierMukai/WeakApproximability/GluingConverse.lean`
#print axioms FourierMukai.WeakApproximability.exists_weakApproximationData_of_setup
#print axioms FourierMukai.WeakApproximability.isWeaklyApproximable_of_setup
-- `FourierMukai/WeakApproximability/CompactlyGeneratedTStructure.lean`
#print axioms FourierMukai.WeakApproximability.exists_aisle_triangle
#print axioms FourierMukai.WeakApproximability.ge_one_iff_of_compactlyGenerated
-- `FourierMukai/WeakApproximability/CompactThick.lean`
#print axioms FourierMukai.WeakApproximability.isCompactAb_obj₃
#print axioms FourierMukai.WeakApproximability.isCompactAb_obj₂
#print axioms FourierMukai.WeakApproximability.isCompactAb_of_retract
#print axioms FourierMukai.WeakApproximability.isCompactAb_of_mem_triangEnvelope
-- `FourierMukai/WeakApproximability/Bounds.lean`
#print axioms FourierMukai.WeakApproximability.exists_factor_step
#print axioms FourierMukai.WeakApproximability.le_of_distTriang_of_eq_comp
#print axioms FourierMukai.WeakApproximability.compactlyGenerated_le_of_le
#print axioms FourierMukai.WeakApproximability.le_compactlyGenerated_of_le
-- `FourierMukai/WeakApproximability/CoprodRetract.lean`
#print axioms FourierMukai.WeakApproximability.mem_coprod_shiftTail_of_retract
#print axioms FourierMukai.WeakApproximability.coprod_shiftTail_biprod_eq_of_mem
-- `FourierMukai/WeakApproximability/GluingNonVacuity.lean`
#print axioms FourierMukai.WeakApproximability.NonVacuity.trivialRecollement

-- [Lan26m] direct images along a proper morphism
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/NoetherianFromSpecStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.isAffine_and_isNoetherianRing_of_isPullback_fromSpecStalk
#print axioms AlgebraicGeometry.Scheme.exists_isPullback_fromSpecStalk_of_isOpenImmersion
#print axioms AlgebraicGeometry.Scheme.isLocallyNoetherian_of_isPullback_fromSpecStalk
-- (`FourierMukai/ForMathlib/CategoryTheory/Adjunction/CounitQuotient.lean`):
#print axioms CategoryTheory.exists_mono_forall_hom_cokernel_eq_zero
#print axioms CategoryTheory.Adjunction.exists_cokernel_hom_isIso_map
-- (`FourierMukai/ForMathlib/CategoryTheory/Triangulated/ConservativeFunctor.lean`):
#print axioms CategoryTheory.Functor.fullFrom
#print axioms CategoryTheory.Functor.fullTo
#print axioms CategoryTheory.Functor.fullFrom_iff
#print axioms CategoryTheory.Functor.fullTo_iff
#print axioms CategoryTheory.Functor.unop_fullFrom_op
#print axioms CategoryTheory.Functor.reflectsIsomorphisms_op
#print axioms CategoryTheory.Functor.isStableUnderRetracts_fullFrom
#print axioms CategoryTheory.Functor.isStableUnderRetracts_fullTo
#print axioms CategoryTheory.Functor.isStableUnderShift_fullFrom
#print axioms CategoryTheory.Functor.reflectsIsomorphisms_of_kernel_le_isZero
#print axioms CategoryTheory.Functor.map_bijective_of_fullFrom
#print axioms CategoryTheory.Functor.isTriangulated_fullFrom
#print axioms CategoryTheory.Functor.map_bijective_of_fullTo
#print axioms CategoryTheory.Functor.isTriangulated_fullTo
#print axioms CategoryTheory.Functor.isThick_fullFrom
#print axioms CategoryTheory.Functor.isThick_fullTo
#print axioms CategoryTheory.Functor.faithful_of_full_of_reflectsIsomorphisms
#print axioms CategoryTheory.Functor.faithful_and_isTriangulated_essImage
-- (`FourierMukai/CategoricalPreliminaries/Mates/Components.lean`):
#print axioms FourierMukai.CategoricalPreliminaries.mate_app_eq_homEquiv
#print axioms FourierMukai.CategoricalPreliminaries.existsUnique_app_eq_homEquiv
#print axioms FourierMukai.CategoricalPreliminaries.map_mate_app_comp_counit
#print axioms FourierMukai.CategoricalPreliminaries.map_unit_comp_mate_app
#print axioms FourierMukai.CategoricalPreliminaries.isIso_mate_of_isEquivalence
-- (`FourierMukai/ForMathlib/CategoryTheory/ObjectProperty/RetractDense.lean`):
#print axioms CategoryTheory.Retract.exists_biprod_iso
#print axioms CategoryTheory.ObjectProperty.IsRetractDense
#print axioms CategoryTheory.ObjectProperty.isRetractDense_iff
#print axioms CategoryTheory.ObjectProperty.isRetractDense_iff_exists_biprod_iso
#print axioms CategoryTheory.Functor.HasRetractDenseImage
#print axioms CategoryTheory.Functor.hasRetractDenseImage_iff
#print axioms CategoryTheory.Functor.HasRetractDenseImage.of_essSurj
#print axioms CategoryTheory.Functor.HasRetractDenseImage.of_essImage_le
#print axioms CategoryTheory.Functor.HasRetractDenseImage.full_of_comp
#print axioms CategoryTheory.Functor.full_and_faithful_and_essSurj_and_hasRetractDenseImage_iff
-- (`FourierMukai/ForMathlib/Algebra/Homology/DerivedCategory/RestrictScalarsLinear.lean`):
#print axioms ModuleCat.mapDerivedCategory_restrictScalars_map_smul_id
#print axioms ModuleCat.map_smul_id_of_adjunction_restrictScalars
-- (`FourierMukai/ForMathlib/Algebra/Homology/HomotopyCategory/MappingConeInvRotate.lean`):
#print axioms CochainComplex.mappingCone.triangle_invRotate_mor₁_f
#print axioms DerivedCategory.mapTriangle_invRotate_mor₁
-- (`FourierMukai/ForMathlib/CategoryTheory/Triangulated/VerdierQuotientRoof.lean`):
#print axioms CategoryTheory.ObjectProperty.rightFraction_map_eq_iff
#print axioms CategoryTheory.ObjectProperty.exists_rightFraction_map_eq
-- (`FourierMukai/ForMathlib/CategoryTheory/Triangulated/UnitCone.lean`):
#print axioms CategoryTheory.Adjunction.exists_map_eq_of_isIso_map
#print axioms CategoryTheory.Adjunction.eq_zero_of_distinguished_unit
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/AffineLimit.lean`):
#print axioms AlgebraicGeometry.Scheme.nonempty_isLimit_of_isColimit_Γ
-- (`FourierMukai/ForMathlib/CategoryTheory/Triangulated/TStructure/CohomologyDevissage.lean`):
#print axioms CategoryTheory.Triangulated.TStructure.prop_of_bounded_of_forall_cohomology
#print axioms CategoryTheory.Triangulated.TStructure.prop_cohomology_of_bounded_of_forall_ne
-- (`FourierMukai/ForMathlib/CategoryTheory/Comma/ArrowZero.lean`):
#print axioms CategoryTheory.Arrow.eq_zero_of_iso
-- (`FourierMukai/ForMathlib/Algebra/MonoidAlgebra/Localization.lean`):
#print axioms AddMonoidAlgebra.isLocalization_away_mapDomainRingHom
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/Morphisms/SeparatedOpenCover.lean`):
#print axioms AlgebraicGeometry.IsSeparated.of_isClosedImmersion_mapDesc
-- (`FourierMukai/ForMathlib/Geometry/Convex/Cone/DoubleDescription.lean`):
#print axioms PointedCone.halfSpaceGenerators
#print axioms PointedCone.nonneg_of_mem_hull_halfSpaceGenerators
#print axioms PointedCone.mem_hull_and_nonneg_iff
#print axioms AddSubmonoid.exists_finset_dual_forall_nonneg_iff
-- (`FourierMukai/ForMathlib/Geometry/Convex/Cone/ExposedFace.lean`):
#print axioms PointedCone.IsFaceOf.of_forall_mem_iff
#print axioms PointedCone.IsFaceOf.exists_subset_forall_mem_iff
#print axioms PointedCone.IsFaceOf.finite_setOf
-- (`FourierMukai/ForMathlib/Geometry/Convex/Cone/FiniteUnion.lean`):
#print axioms PointedCone.exists_forall_mem_of_forall_exists_mem
-- (`FourierMukai/Toric/Basic.lean`):
#print axioms FourierMukai.Toric.characterPairing_tmul
#print axioms FourierMukai.Toric.mem_dualMonoid
#print axioms FourierMukai.Toric.dualMonoid_anti
#print axioms FourierMukai.Toric.mem_signedHalfSpace
#print axioms FourierMukai.Toric.mem_signedHalfSpace_one
#print axioms FourierMukai.Toric.mem_signedHalfSpace_neg_one
#print axioms FourierMukai.Toric.mem_signedHalfSpace_zero
#print axioms FourierMukai.Toric.mem_cutFan
-- (`FourierMukai/Toric/Cone.lean`):
#print axioms FourierMukai.Toric.IsRationalCone.exists_finset_mem_dualMonoid_iff
#print axioms FourierMukai.Toric.ext_characterPairing
#print axioms FourierMukai.Toric.exists_finset_mem_hull_iff_forall_nonneg
#print axioms FourierMukai.Toric.exists_finset_mem_hull_iff_forall_nonneg'
#print axioms FourierMukai.Toric.isRationalCone_iff
#print axioms FourierMukai.Toric.IsRationalCone.inf_signedHalfSpace
#print axioms FourierMukai.Toric.IsRationalCone.isFaceOf_iff
#print axioms FourierMukai.Toric.IsRationalCone.of_isFaceOf
#print axioms FourierMukai.Toric.IsRationalCone.fg_dualMonoid
#print axioms FourierMukai.Toric.IsFan.inf_mem
#print axioms FourierMukai.Toric.IsFan.isFaceOf_of_le
#print axioms FourierMukai.Toric.IsRationalCone.isFan_setOf_isFaceOf
#print axioms FourierMukai.Toric.IsRationalCone.mem_dualMonoid_inf_iff
#print axioms FourierMukai.Toric.IsRationalCone.isLocalization_away_dualMonoid
#print axioms FourierMukai.Toric.IsRationalCone.exists_nsmul_sub_nsmul_mem_dualMonoid
#print axioms FourierMukai.Toric.coe_dualMonoid_inf_signedHalfSpace_zero
#print axioms FourierMukai.Toric.dualMonoid_eq_inf
#print axioms FourierMukai.Toric.IsRationalCone.exists_mem_dualMonoid_neg_mem
#print axioms FourierMukai.Toric.IsRationalCone.dualMonoid_inf
-- (`FourierMukai/Toric/CutFan.lean`):
#print axioms FourierMukai.Toric.signedHalfSpace_neg
#print axioms FourierMukai.Toric.cutFan_neg
#print axioms FourierMukai.Toric.IsRefinement.trans
#print axioms FourierMukai.Toric.IsFan.exists_inf_signedHalfSpace_eq
#print axioms FourierMukai.Toric.isFan_cutFan
#print axioms FourierMukai.Toric.isRefinement_cutFan
#print axioms FourierMukai.Toric.mem_foldl_cutFan
#print axioms FourierMukai.Toric.IsRefinement.exists_mem_le
#print axioms FourierMukai.Toric.IsRefinement.exists_foldl_cutFan_eq
-- (`FourierMukai/Toric/Defs.lean`):
#print axioms FourierMukai.Toric.characterPairing
#print axioms FourierMukai.Toric.IsRationalCone
#print axioms FourierMukai.Toric.IsFan
#print axioms FourierMukai.Toric.IsRefinement
#print axioms FourierMukai.Toric.dualMonoid
#print axioms FourierMukai.Toric.signedHalfSpace
#print axioms FourierMukai.Toric.cutFan
#print axioms FourierMukai.Toric.affineToricScheme
#print axioms FourierMukai.Toric.affineToricMap
-- (`FourierMukai/Toric/Scheme/Affine.lean`):
#print axioms FourierMukai.Toric.affineToricMap_refl
#print axioms FourierMukai.Toric.affineToricMap_comp
#print axioms FourierMukai.Toric.affineToricMap_mem_basicOpen_iff
#print axioms FourierMukai.Toric.IsRationalCone.isOpenImmersion_affineToricMap
#print axioms FourierMukai.Toric.IsRationalCone.opensRange_affineToricMap
#print axioms FourierMukai.Toric.IsRationalCone.exists_affineToricMap_eq
-- (`FourierMukai/Toric/Scheme/Basic.lean`):
#print axioms FourierMukai.Toric.isPullback_affineToricScheme
#print axioms FourierMukai.Toric.toricScheme.affineToricMap_ι
#print axioms FourierMukai.Toric.toricScheme.ι_affineToricMap_apply
#print axioms FourierMukai.Toric.toricScheme.hom_ext
#print axioms FourierMukai.Toric.toricScheme.ι_desc
#print axioms FourierMukai.Toric.toricScheme.ι_toSpec
#print axioms FourierMukai.Toric.toricScheme.opensRange_ι_mono
#print axioms FourierMukai.Toric.toricScheme.opensRange_ι_inf
#print axioms FourierMukai.Toric.affineBaseChange
#print axioms FourierMukai.Toric.affineToricMap_affineBaseChange
#print axioms FourierMukai.Toric.isPullback_affineToricMap_affineBaseChange
#print axioms FourierMukai.Toric.toricScheme.baseChange
#print axioms FourierMukai.Toric.toricScheme.ι_baseChange
#print axioms FourierMukai.Toric.toricScheme.isPullback_affineBaseChange_ι
#print axioms FourierMukai.Toric.toricScheme.isPullback_baseChange
#print axioms FourierMukai.Toric.toricScheme.exists_ι_eq
#print axioms FourierMukai.Toric.toricScheme.iSup_opensRange_ι
#print axioms FourierMukai.Toric.toricScheme.openCover
#print axioms FourierMukai.Toric.toricScheme.isPullback_affineToricMap_ι
#print axioms FourierMukai.Toric.toricScheme.isSeparated_toSpec
#print axioms FourierMukai.Toric.toricScheme.locallyOfFiniteType_toSpec
#print axioms FourierMukai.Toric.toricScheme.compactSpace
#print axioms FourierMukai.Toric.toricScheme.quasiCompact_toSpec
-- (`FourierMukai/Toric/Scheme/Defs.lean`):
#print axioms FourierMukai.Toric.affineToricFunctor
#print axioms FourierMukai.Toric.isOpenImmersion_affineToricFunctor_map
#print axioms FourierMukai.Toric.isLocallyDirected_affineToricFunctor
#print axioms FourierMukai.Toric.small_of_isFan
#print axioms FourierMukai.Toric.toricScheme
#print axioms FourierMukai.Toric.toricScheme.ι
#print axioms FourierMukai.Toric.toricScheme.isOpenImmersion_ι
#print axioms FourierMukai.Toric.toricScheme.desc
#print axioms FourierMukai.Toric.toricScheme.toSpec
-- (`FourierMukai/Toric/Scheme/Refinement.lean`):
#print axioms FourierMukai.Toric.affineToricMap_comp_ι_eq
#print axioms FourierMukai.Toric.IsRefinement.existsUnique_hom
#print axioms FourierMukai.Toric.toricScheme.map
#print axioms FourierMukai.Toric.toricScheme.ι_map
#print axioms FourierMukai.Toric.toricScheme.eq_map
#print axioms FourierMukai.Toric.toricScheme.map_preimage_opensRange_ι
#print axioms FourierMukai.Toric.toricScheme.map_comp_map
#print axioms FourierMukai.Toric.toricScheme.map_toSpec
#print axioms FourierMukai.Toric.toricScheme.map_baseChange
#print axioms FourierMukai.Toric.toricScheme.isPullback_baseChange_map
-- (`FourierMukai/ForMathlib/CategoryTheory/Adjunction/SplitUnit.lean`):
#print axioms CategoryTheory.IsSplitMono.comp
#print axioms CategoryTheory.NatTrans.isSplitMono_app_of_iso
#print axioms CategoryTheory.Adjunction.isSplitMono_unit_app_of_isSplitMono
#print axioms CategoryTheory.Adjunction.exists_comp_eq_of_isSplitMono_unit_app
#print axioms CategoryTheory.Adjunction.map_map_eq_zero
-- (`FourierMukai/ForMathlib/CategoryTheory/Triangulated/Subcategory.lean`):
#print axioms CategoryTheory.ObjectProperty.prop_iff_of_trW
-- (`FourierMukai/ForMathlib/Algebra/Homology/DerivedCategory/MapSingle.lean`):
#print axioms CategoryTheory.Functor.comp_eq_map_of_eq
#print axioms CategoryTheory.Functor.mapDerivedCategory_map_mkHomFromSingle
-- (`FourierMukai/ForMathlib/CategoryTheory/Adjunction/Square.lean`):
#print axioms CategoryTheory.Adjunction.exists_iso_homEquiv_symm_comp
#print axioms CategoryTheory.Adjunction.isIso_map_homEquiv_symm
#print axioms CategoryTheory.Adjunction.exists_iso_map_comp_eq_of_square
#print axioms CategoryTheory.Adjunction.epi_and_exists_comp_eq_of_isIso_homEquiv_symm
#print axioms CategoryTheory.Functor.isIso_map_of_comp_eq
-- (`FourierMukai/ForMathlib/CategoryTheory/Triangulated/ShiftFactorization.lean`):
#print axioms CategoryTheory.Pretriangulated.exists_shift_triangle_and_factorization
#print axioms CategoryTheory.Triangulated.TStructure.shift_map_comp_eq_zero
-- (`FourierMukai/Toric/CutAlgebra.lean`):
#print axioms FourierMukai.Toric.inf_signedHalfSpace_zero_le
#print axioms FourierMukai.Toric.exists_map_sub_map_eq
#print axioms FourierMukai.Toric.existsUnique_map_eq_and_map_eq
#print axioms FourierMukai.Toric.IsRationalCone.finite_eval₂RingHom
#print axioms DerivedCategory.map_commShiftIso_comp_shiftIso_comp_factors
#print axioms CategoryTheory.Functor.commShift_leftDerivedCounit
#print axioms CategoryTheory.Functor.map_shiftIso_comp_of_factors
#print axioms CategoryTheory.Functor.CommShift.map_ofComp_hom_app_comp
-- (`FourierMukai/ForMathlib/RingTheory/Trace/IdempotentLift.lean`):
#print axioms PrimeSpectrum.exists_isIdempotentElem_of_isArtinianRing
#print axioms exists_trace_notMem_maximalIdeal
-- (`FourierMukai/ForMathlib/RingTheory/Trace/Pi.lean`):
#print axioms Algebra.existsUnique_forall_eq_trace_mul
-- (`FourierMukai/ForMathlib/RingTheory/Trace/IdempotentLift.lean`):
#print axioms Algebra.trace_ne_zero_of_isIdempotentElem
#print axioms Algebra.trace_eq_zero_of_isNilpotent
-- (`FourierMukai/ForMathlib/RingTheory/Trace/Pi.lean`):
#print axioms Algebra.trace_pi_single

-- (`FourierMukai/ForMathlib/Algebra/Homology/DerivedCategory/SingleUniqueness.lean`):
#print axioms DerivedCategory.nonempty_iso_of_singleFunctor_shift_iso
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/SpecToStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_comp
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_comp_specMap
#print axioms AlgebraicGeometry.Scheme.Hom.specMap_specToStalk
#print axioms AlgebraicGeometry.Scheme.Hom.isUnit_specToStalk_iff
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_id
#print axioms AlgebraicGeometry.Scheme.Hom.appLE_germ
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_stalkSpecializes
#print axioms AlgebraicGeometry.Scheme.Hom.exists_specToStalk_mul_eq
#print axioms AlgebraicGeometry.Scheme.Hom.isLocalHom_specToStalk
-- (`FourierMukai/ForMathlib/RingTheory/DiscreteValuationRing/Dominated.lean`):
#print axioms RingEquiv.addVal_apply
#print axioms RingHom.HasDenominator.ringEquiv_comp
#print axioms RingHom.HasDenominator.surjective
#print axioms RingHom.HasDenominator.exists_lt
-- (`FourierMukai/ForMathlib/AlgebraicGeometry/SpecToStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk
-- (`FourierMukai/ForMathlib/RingTheory/DiscreteValuationRing/Dominated.lean`):
#print axioms RingHom.HasDenominator
