/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometry
import TriangulatedCategories.WeakApproximability.GluingNonVacuity
import TriangulatedCategories.WeakApproximability.PreferredClassTransport

/-!
# Axiom audit

Run `lean test/Audit.lean` to print the axioms of the headline declarations.
None depends on `sorryAx`: the tree has no `sorry`.
-/


-- Proved (no `sorryAx` expected):
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isIso_app_shift
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isIso_app_zero
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isIso_app_of_distinguished
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isoLocus_isTriangulated
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isoLocus_isClosedUnderIsomorphisms
-- Audit: the Type-valued `IsCompact` is uninhabited
-- (`library/TriangulatedCategories/Generation/CompactnessRefutation.lean`):
#print axioms DCAG.CategoricalPreliminaries.not_isCompact_of_hasZeroObject
-- Non-vacuity of the additive compactness used by Lemmas 2.4 and 2.5:
-- One direction of Lemma 2.4 (`library/TriangulatedCategories/Generation/CompactGeneration.lean`):
#print axioms
    DCAG.CategoricalPreliminaries.ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top
#print axioms DCAG.CategoricalPreliminaries.isZeroDetecting_of_isLocalizingGenerator
-- Neeman 1996, Theorem 5.1 (both directions; used by GL26 Lemma 5.11):
#print axioms
    DCAG.CategoricalPreliminaries.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
#print axioms DCAG.CategoricalPreliminaries.Adjunction.bijective_postcomp_sigmaComparison
#print axioms DCAG.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_of_detects
#print axioms
    DCAG.CategoricalPreliminaries.Adjunction.left_adjoint_additive_of_pretriangulated
#print axioms
    DCAG.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_of_isCompactAb
#print axioms
    DCAG.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff_of_isStableUnderShift
#print axioms DCAG.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff
#print axioms
    DCAG.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff_of_singlyCompactlyGenerated
#print axioms DCAG.CategoricalPreliminaries.Trinatural.id
#print axioms DCAG.CategoricalPreliminaries.Trinatural.comp
#print axioms DCAG.CategoricalPreliminaries.isIso_app_of_retract
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isoLocus_isStableUnderRetracts
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isIso_of_isClassicalGenerator
#print axioms DCAG.CategoricalPreliminaries.isIso_app_coproduct
#print axioms DCAG.CategoricalPreliminaries.Trinatural.isIso_app_coprod
#print axioms DCAG.CategoricalPreliminaries.mate_eq_mateEquiv
#print axioms DCAG.CategoricalPreliminaries.isIso_mate_iff
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twist
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.twist
#print axioms DCAG.CategoricalPreliminaries.unitsComparisonIso_spec
#print axioms DCAG.CategoricalPreliminaries.Adjunction.existsUnique_twist_eq
#print axioms DCAG.CategoricalPreliminaries.representablyFullyFaithful_iff
#print axioms DCAG.CategoricalPreliminaries.adjunction_isEquivalence_tfae
-- GL26 Definition 7.7 and Lemma 7.8, the double categories of adjunctions and the mate
-- isomorphism (`library/TriangulatedCategories/Mates/Double.lean`):
#print axioms DCAG.CategoricalPreliminaries.lAdj
#print axioms DCAG.CategoricalPreliminaries.rAdj
#print axioms DCAG.CategoricalPreliminaries.lAdjIsoRAdj
#print axioms DCAG.CategoricalPreliminaries.mateEquiv_sqHComp
#print axioms DCAG.CategoricalPreliminaries.mateEquiv_id_square
#print axioms DCAG.CategoricalPreliminaries.mateEquiv_sqVComp
#print axioms DCAG.CategoricalPreliminaries.lAdjIsoRAdjCat
-- GL26 §7.2, Lemmas 7.12, 7.13, 7.15, 7.17
-- (`library/TriangulatedCategories/Mates/BaseChange.lean`):
#print axioms DCAG.CategoricalPreliminaries.PullPushData.conjugateEquiv_lam
#print axioms DCAG.CategoricalPreliminaries.PullPushData.thetaLeftMate_eq_theta
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_of_isIso_xi
#print axioms DCAG.CategoricalPreliminaries.PullPushData.betaLeftMate_eq_beta
#print axioms DCAG.CategoricalPreliminaries.PullPushData.rho_vert_comp_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_vert_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.xi_vert_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_cube_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.beta_cube_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_map_beta_app_push_iff
#print axioms CategoryTheory.IsPullback.exists_cube
#print axioms CategoryTheory.IsPullback.exists_cube_of_factorizations
#print axioms CategoryTheory.Functor.isIso_map_iff_of_isZero_iff
#print axioms DCAG.CategoricalPreliminaries.constPullPushData
#print axioms DCAG.CategoricalPreliminaries.constPullPushData_isIso_theta
-- GL26 Remark 7.23 (`TriangulatedCategories/Mates/BaseChange.lean`,
-- `…/Mates/AdjointTriple.lean`):
#print axioms DCAG.CategoricalPreliminaries.PullPushData.tfae_conj
#print axioms DCAG.CategoricalPreliminaries.PullPushData.unitSquare_pullComp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.counitSquare_pullComp
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.cross_assoc
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.cross_id_comp
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.cross_comp_id
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.dual
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.dual_theta
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.dual_xi
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.dual_beta
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.isIso_dual_theta_iff
#print axioms DCAG.CategoricalPreliminaries.constAdjointTriple
-- GL26 Remark 7.23 (1), (2), the pseudofunctors into `Adj Cat` (`…/Mates/AdjPseudofunctor.lean`,
-- `Preliminaries/Categories/Bicategory/`):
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
#print axioms DCAG.CategoricalPreliminaries.PullPushData.toPseudofunctor
#print axioms DCAG.CategoricalPreliminaries.PullPushData.ofPseudofunctor
#print axioms DCAG.CategoricalPreliminaries.PullPushData.ofPseudofunctor_toPseudofunctor
#print axioms DCAG.CategoricalPreliminaries.PullPushData.toPseudofunctor_ofPseudofunctor
#print axioms DCAG.CategoricalPreliminaries.PullPushData.equivPseudofunctor
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.pushCrossPseudofunctor
-- Non-vacuity: the pseudofunctors of the constant adjoint pair and of the constant adjoint triple.
example (S : Type) [CategoryTheory.Category.{0} S] (C : Type) [CategoryTheory.Category.{0} C] :
    CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete Sᵒᵖ)
      (CategoryTheory.Bicategory.Adj CategoryTheory.Cat.{0, 0}) :=
  (DCAG.CategoricalPreliminaries.constPullPushData S C).toPseudofunctor
example (S : Type) [CategoryTheory.Category.{0} S] (C : Type) [CategoryTheory.Category.{0} C] :
    CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete S)
      (CategoryTheory.Bicategory.Adj CategoryTheory.Cat.{0, 0}) :=
  (DCAG.CategoricalPreliminaries.constAdjointTriple S C).pushCrossPseudofunctor
-- GL26 Remark 7.23 (3), existence and uniqueness (`…/Mates/AdjointTripleExtension.lean`):
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pull_assoc_of_push_assoc
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pull_id_comp_of_push_id_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pull_comp_id_of_push_comp_id
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pushComp_eq
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pushId_eq
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pullComp_eq
#print axioms DCAG.CategoricalPreliminaries.PullPushData.pullId_eq
#print axioms DCAG.CategoricalPreliminaries.PullPushData.ofPush
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.crossComp_eq
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.crossId_eq
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.ofPullPushData
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.ofPull
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.ofPush
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.isAdjointTriple
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.isAdjointTriple_iff
#print axioms DCAG.CategoricalPreliminaries.IsAdjointTriple.dual
#print axioms CategoryTheory.conjugateEquiv_eq_iff_homEquiv
#print axioms DCAG.CategoricalPreliminaries.AdjointTriple.ofIsAdjointTriple
#print axioms
    DCAG.CategoricalPreliminaries.AdjointTriple.existsUnique_isAdjointTriple_of_pull
#print axioms
    DCAG.CategoricalPreliminaries.AdjointTriple.existsUnique_isAdjointTriple_of_push
-- The pullback pseudofunctor and its restrictions (`…/Mates/PullPseudofunctor.lean`,
-- `…/Mates/Restrict.lean`, `…/Mates/RestrictTheta.lean`):
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.toPullPushData
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.restrict
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.theta_app_hom
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.isIso_theta_iff
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.thetaLift
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.thetaLift_app_hom
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.theta_eq_thetaLift
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.theta_eq_of_app
-- Countable rings (`Preliminaries/CommutativeAlgebra/CountableRing.lean`):
#print axioms Zsqrtd.instCountable
#print axioms Polynomial.countable
#print axioms RatFunc.instCountable
-- Right adjoints of tensoring with the unit (`Preliminaries/Categories/Monoidal/`) and
-- kernels of short complexes (`Preliminaries/HomologicalAlgebra/ShortComplex/`), for GL26 Example 2.17:
#print axioms CategoryTheory.MonoidalCategory.rightUnitor_inv_whiskerLeft_unit_rightUnitor_hom
#print axioms CategoryTheory.MonoidalCategory.comp_rightUnitor_inv_comp_eq
#print axioms CategoryTheory.MonoidalCategory.tensorUnitRightAdjointIso
#print axioms CategoryTheory.MonoidalCategory.tensorUnitRightAdjointIso_hom_app
#print axioms CategoryTheory.MonoidalCategory.comp_tensorUnitRightAdjointIso_hom_app_unit
#print axioms CategoryTheory.MonoidalCategory.map_op_app_comp_tensorUnitRightAdjointIso_hom_app
#print axioms CategoryTheory.MonoidalCategory.exists_iso_map_op_app_comp_hom_eq
#print axioms CategoryTheory.ShortComplex.Exact.isoOfMono
-- GL26 Remark C.5 (e) (`TriangulatedCategories/Mates/AdjunctionUnits.lean`):
#print axioms DCAG.CategoricalPreliminaries.Adjunction.isIso_unit_iff_of_adjunction
#print axioms DCAG.CategoricalPreliminaries.Adjunction.isIso_counit_iff_of_adjunction
#print axioms CategoryTheory.mateEquiv_op
#print axioms CategoryTheory.conjugateEquiv_op
-- GL26 Lemma 10.2 in the cube of Setup 2.20
-- (`FourierMukaiTheory/BaseChange/IntegralTransformCube.lean`):
#print axioms DCAG.BaseChange.FMCube.counitSquare_alpha_beta
#print axioms DCAG.BaseChange.FMCube.mateEquiv_alpha_eq_beta
#print axioms DCAG.BaseChange.FMCube.mateEquiv_symm_beta_eq_alpha
#print axioms DCAG.CategoricalPreliminaries.mates_hom_square
#print axioms DCAG.CategoricalPreliminaries.mates_hom_square_eq_mate
#print axioms DCAG.CategoricalPreliminaries.mate_eq_tfae
#print axioms DCAG.CategoricalPreliminaries.unit_isMate
#print axioms DCAG.CategoricalPreliminaries.counit_isMate
#print axioms DCAG.CategoricalPreliminaries.mateEquiv_trans_mateEquiv
#print axioms DCAG.CategoricalPreliminaries.conjugateEquiv_comp_of_eq
#print axioms
    DCAG.CategoricalPreliminaries.Trinatural.isIso_iff_of_precomp_essentiallyDense₀
#print axioms
    DCAG.CategoricalPreliminaries.Trinatural.isIso_iff_of_precomp_isEssentiallyDense
#print axioms DCAG.CategoricalPreliminaries.isEssentiallyDense_iff_essentiallyDense₀
#print axioms
    DCAG.CategoricalPreliminaries.Adjunction.exists_restrictFunctor_iso_of_adjunction
#print axioms
    DCAG.CategoricalPreliminaries.isEquivalence_iff_compactRestriction_isEquivalence
#print axioms DCAG.CategoricalPreliminaries.Trinatural.ofNatTrans
#print axioms DCAG.CategoricalPreliminaries.Trans.areMates_tfae_isTransAdjunction
#print axioms DCAG.CategoricalPreliminaries.Trans.instBicategory
#print axioms DCAG.CategoricalPreliminaries.Trans.instStrict
#print axioms DCAG.CategoricalPreliminaries.Trans.forget
#print axioms DCAG.CategoricalPreliminaries.Trans.forget_map₂_injective
#print axioms DCAG.CategoricalPreliminaries.Trans.TwoCellData.eq_ofBicategory
#print axioms DCAG.CategoricalPreliminaries.Trans.TwoCellData.ofBicategory_isOverCat
#print axioms DCAG.CategoricalPreliminaries.Trans.TwoCellData.isBicategory_ofBicategory
#print axioms DCAG.CategoricalPreliminaries.Trans.TwoCellData.isBicategory_of_isOverCat
#print axioms
    DCAG.CategoricalPreliminaries.Trans.TwoCellData.existsUnique_isBicategory_isOverCat
#print axioms DCAG.CategoricalPreliminaries.Trans.IsTransnatural.hcomp
#print axioms DCAG.CategoricalPreliminaries.Trans.isTransAdjunction_iff
#print axioms DCAG.CategoricalPreliminaries.Trans.areMates_tfae
#print axioms DCAG.CategoricalPreliminaries.Trans.existsUnique_isTransAdjunction
#print axioms DCAG.CategoricalPreliminaries.Trans.isLeftAdjoint_iff_exists_isTransAdjunction
#print axioms DCAG.CategoricalPreliminaries.Trans.isEquivalence_iff_exists_isTransnatural
-- GL26 Definitions B.8, B.9, the 2-category `Triang`
-- (`library/TriangulatedCategories/TwoCategory/Triangulated.lean`):
#print axioms DCAG.CategoricalPreliminaries.Triang.instBicategory
#print axioms DCAG.CategoricalPreliminaries.Triang.forget
#print axioms DCAG.CategoricalPreliminaries.Triang.forget_faithful
#print axioms DCAG.CategoricalPreliminaries.Triang.adjunctionOfCommShift
#print axioms DCAG.CategoricalPreliminaries.Triang.Adjunction.toCat
#print axioms DCAG.CategoricalPreliminaries.Triang.isAdjunctionInTriang_iff
-- GL26 Lemma C.1 in a bicategory and in `Triang`
-- (`library/TriangulatedCategories/Mates/AdjunctionUnitsBicategory.lean`):
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.unitsComparison_eq_conjugateEquiv
#print axioms DCAG.CategoricalPreliminaries.unit_comp_hom_app_comp_hom_app
#print axioms DCAG.CategoricalPreliminaries.whiskerLeft_unit_comp_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.adj_id_counit_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_section_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_id_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_app_comp_map_unit_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_comp_whiskerLeft_unit
#print axioms DCAG.CategoricalPreliminaries.Adjunction.mate_id_eq_iff
#print axioms DCAG.CategoricalPreliminaries.Adjunction.unit_eq_iff
#print axioms DCAG.CategoricalPreliminaries.Adjunction.counit_eq_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_id_eq_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.unit_eq_comp_whiskerLeft_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.whiskerRight_comp_counit_eq_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.unit_eq_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.counit_eq_iff
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.unit_comp_whiskerLeft_unitsComparison
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.unitsComparison_whiskerRight_comp_counit
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.unitsComparisonIso_spec
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.exists_iso_hom_eq_unitsComparison
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.exists_adjunction_unit_eq_and_counit_eq
#print axioms DCAG.CategoricalPreliminaries.Triang.twist_and_unitsComparisonIso_spec
#print axioms DCAG.CategoricalPreliminaries.Triang.unitsComparison_τ
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twist_commShift
#print axioms DCAG.CategoricalPreliminaries.Adjunction.unitsComparison_commShift
-- GL26 Lemmas 7.4, 7.6, 7.9 in a bicategory and in `Triang`
-- (`library/TriangulatedCategories/Mates/Bicategory.lean`):
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_iff_unitSquare
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_iff_counitSquare
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_eq_tfae
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_trans_mateEquiv
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.conjugateEquiv_comp_of_eq
#print axioms DCAG.CategoricalPreliminaries.Triang.mateEquiv_τ
#print axioms DCAG.CategoricalPreliminaries.Triang.conjugateEquiv_τ
#print axioms DCAG.CategoricalPreliminaries.Triang.mateEquiv_eq_tfae
#print axioms DCAG.CategoricalPreliminaries.Triang.mateEquiv_trans_mateEquiv
#print axioms DCAG.CategoricalPreliminaries.Triang.conjugateEquiv_comp_of_eq
-- GL26 Lemma-Definition 7.10 in a bicategory and in `Triang`
-- (`library/TriangulatedCategories/Mates/AdjointEquivalenceBicategory.lean`):
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.postcompAdjunction
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.representablyFullyFaithful_left_iff_isIso_unit
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.representablyFullyFaithful_right_iff_isIso_counit
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.leftComparison_eq_conjugateEquiv_symm
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.unit_comp_leftComparison_whiskerRight
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.whiskerLeft_leftComparison_comp_counit
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.adjunction_isEquivalence_tfae
#print axioms DCAG.CategoricalPreliminaries.Triang.adjunction_isEquivalence_tfae
-- GL26 Lemma 7.2(1), Remark 7.5(1)
-- (`library/TriangulatedCategories/Mates/Bicategory.lean`) and Lemma 7.11
-- (`library/TriangulatedCategories/Mates/{AdjointEquivalenceBicategory,Calculus}.lean`):
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.leftInverse_rightInverse_mateEquiv
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_id_eq_unit
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.mateEquiv_counit_eq_id
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.isIso_conjugateEquiv_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.conjugateEquiv_inv_eq_inv
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_symm
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_iff
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.IsEquivalence.exists_leftAdjoint
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms DCAG.CategoricalPreliminaries.isIso_conjugateEquiv_iff
#print axioms DCAG.CategoricalPreliminaries.conjugateEquiv_inv_eq_inv
#print axioms DCAG.CategoricalPreliminaries.isIso_mate_iff_of_isEquivalence
-- GL26 Lemma B.4 from Lemma 7.4, Lemma B.10(1) uniqueness
-- (`library/TriangulatedCategories/TwoCategory/Transadjunction.lean`):
#print axioms DCAG.CategoricalPreliminaries.Trans.counitTransnatural_iff_counitSquare
#print axioms DCAG.CategoricalPreliminaries.Trans.unitTransnatural_iff_unitSquare
#print axioms DCAG.CategoricalPreliminaries.Trans.homSquare_iff_homLadder
#print axioms DCAG.CategoricalPreliminaries.unitTransnatural_commShiftIso
#print axioms DCAG.CategoricalPreliminaries.existsUnique_unitTransnatural
#print axioms DCAG.CategoricalPreliminaries.unitTransnatural_rightAdjointCommShift
#print axioms DCAG.CategoricalPreliminaries.counitTransnatural_commShiftIso
#print axioms DCAG.CategoricalPreliminaries.counitTransnatural_leftAdjointCommShift
-- GL26 Lemma B.5(1), Lemma B.10(1) for left adjoints
-- (`library/TriangulatedCategories/TwoCategory/Transadjunction.lean`); the remark after
-- Lemma C.1, the action of `Aut(F)`
-- (`library/TriangulatedCategories/Mates/AdjunctionUnits.lean`):
#print axioms DCAG.CategoricalPreliminaries.Trans.existsUnique_isTransAdjunction_left
#print axioms
    DCAG.CategoricalPreliminaries.Trans.isRightAdjoint_iff_exists_isTransAdjunction
#print axioms DCAG.CategoricalPreliminaries.isTriangulated_leftAdjoint_and_isTrinatural
#print axioms DCAG.CategoricalPreliminaries.existsUnique_counitTransnatural
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twistLeft
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twistLeft_trans
#print axioms DCAG.CategoricalPreliminaries.Adjunction.existsUnique_twistLeft_eq
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twist_twistLeft
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.twistLeft
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.twist_twistLeft
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.conjugateAutMulEquiv
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.exists_mulEquiv_aut_conjugateEquiv
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.existsUnique_aut_smul_eq
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.existsUnique_autOp_smul_eq
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.exists_mulAction_aut_existsUnique_smul_eq
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.exists_mulAction_autOp_existsUnique_smul_eq
#print axioms
    DCAG.CategoricalPreliminaries.Bicategorical.exists_mulAction_aut_autOp_smulCommClass
#print axioms DCAG.CategoricalPreliminaries.Adjunction.nonempty_iso_triangle_unit_and_counit
#print axioms DCAG.CategoricalPreliminaries.not_isIso_grpCatAdj_unit_app_pEmpty
#print axioms DCAG.CategoricalPreliminaries.exists_isIso_not_isIso_mate
-- GL26 Definition B.8: `Triang` is strict and a 2-subcategory of `Trans`
-- (`library/TriangulatedCategories/TwoCategory/Triangulated.lean`):
#print axioms DCAG.CategoricalPreliminaries.Triang.instStrict
#print axioms DCAG.CategoricalPreliminaries.Triang.toTrans
#print axioms DCAG.CategoricalPreliminaries.Triang.toTrans_map₂_bijective
-- GL26 Definition B.8, the 2-functor to the printed `Trans`; Lemma B.10 and Lemma B.5 in the
-- 2-categories (`…/TwoCategory/Triangulated.lean`, `…/TwoCategory/Translation.lean`,
-- `Preliminaries/DerivedCategories/Shift/CommShift.lean`, `Preliminaries/Categories/Bicategory/`):
#print axioms CategoryTheory.Functor.CommShift.ext
#print axioms CategoryTheory.Functor.CommShift.isoAdd'_left_injective
#print axioms CategoryTheory.Functor.CommShift.ext_of_one
#print axioms CategoryTheory.Functor.CommShift.equivOfOne
#print axioms CategoryTheory.Functor.isTriangulated_ofOne_iff
#print axioms DCAG.CategoricalPreliminaries.Trinatural.ofIsTrinatural
#print axioms DCAG.CategoricalPreliminaries.Triang.Hom.ofOne_commShiftIso_one
#print axioms
    DCAG.CategoricalPreliminaries.commShift_eq_leftAdjointCommShift_of_isTrinatural_counit
#print axioms CategoryTheory.StrictPseudofunctor.ext_of_toPrelaxFunctor
#print axioms CategoryTheory.Bicategory.InducedBicategory.eqToHom_comp_comp_eqToHom_hom
#print axioms DCAG.CategoricalPreliminaries.isLeftAdjoint_iff_exists_isTrinatural
#print axioms DCAG.CategoricalPreliminaries.isRightAdjoint_iff_exists_isTrinatural
#print axioms DCAG.CategoricalPreliminaries.Triang.toCatWithTranslation
#print axioms DCAG.CategoricalPreliminaries.Triang.toCatWithTranslation_comp_toTrans
#print axioms DCAG.CategoricalPreliminaries.Triang.toCatWithTranslation_map_injective
#print axioms DCAG.CategoricalPreliminaries.Triang.toCatWithTranslation_map₂_bijective
-- GL26 Appendix B, introduction: neither containment is full on 1-morphisms
-- (`…/TwoCategory/Fullness.lean`):
#print axioms
    DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.exists_forall_isEmpty_forget_map_iso
#print axioms
    DCAG.CategoricalPreliminaries.Triang.exists_forall_isEmpty_toCatWithTranslation_map_iso
#print axioms DCAG.CategoricalPreliminaries.Triang.Hom.rightAdjoint
#print axioms DCAG.CategoricalPreliminaries.Triang.Hom.leftAdjoint
#print axioms DCAG.CategoricalPreliminaries.Triang.isAdjunctionInTriang_rightAdjoint
#print axioms DCAG.CategoricalPreliminaries.Triang.eq_rightAdjoint_of_isAdjunctionInTriang
#print axioms DCAG.CategoricalPreliminaries.Triang.isLeftAdjoint_iff
#print axioms DCAG.CategoricalPreliminaries.Triang.isAdjunctionInTriang_leftAdjoint
#print axioms DCAG.CategoricalPreliminaries.Triang.eq_leftAdjoint_of_isAdjunctionInTriang
#print axioms DCAG.CategoricalPreliminaries.Triang.isRightAdjoint_iff
#print axioms DCAG.CategoricalPreliminaries.Triang.isEquivalence_iff_exists_triequivalence
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.Transadjunction.toCat
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isLeftAdjoint_iff
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isRightAdjoint_iff
#print axioms
    DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence
-- Non-vacuity: the identity of a triangulated category, and of a category with translation,
-- has both adjoints and is an equivalence in the 2-category.
example (X : DCAG.CategoricalPreliminaries.Triang.TriangCat.{0, 1}) :
    CategoryTheory.Bicategory.IsLeftAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      CategoryTheory.Bicategory.IsRightAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      ∃ e : DCAG.CategoricalPreliminaries.Triang.Triequivalence X X, e.hom =
        CategoryTheory.CategoryStruct.id X :=
  ⟨(DCAG.CategoricalPreliminaries.Triang.isLeftAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsLeftAdjoint),
    (DCAG.CategoricalPreliminaries.Triang.isRightAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsRightAdjoint),
    (DCAG.CategoricalPreliminaries.Triang.isEquivalence_iff_exists_triequivalence _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence)⟩
example (X : DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.{0, 1}) :
    CategoryTheory.Bicategory.IsLeftAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      CategoryTheory.Bicategory.IsRightAdjoint (CategoryTheory.CategoryStruct.id X) ∧
      ∃ e : DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.Transequivalence X X,
        e.hom = CategoryTheory.CategoryStruct.id X :=
  ⟨(DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isLeftAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsLeftAdjoint),
    (DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isRightAdjoint_iff _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsRightAdjoint),
    (DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isEquivalence_iff_exists_transequivalence _).1
      (inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence)⟩
-- GL26 Definition B.1(1), Lemma B.2 with autoequivalences
-- (`library/TriangulatedCategories/TwoCategory/Translation.lean`):
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.instBicategory
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.instStrict
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.forget
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.forget_map₂_injective
#print axioms
    DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.existsUnique_twoCellData
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.adjunctionMk
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.adjunctionHom
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.isAdjunctionInTrans_iff
#print axioms DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.areMates_tfae
#print axioms
    DCAG.CategoricalPreliminaries.Trans.CatWithTranslation.existsUnique_isAdjunctionInTrans
#print axioms DCAG.CategoricalPreliminaries.isTrinatural_iff
#print axioms DCAG.CategoricalPreliminaries.isTrinaturalTriangulated_iff
#print axioms DCAG.CategoricalPreliminaries.isTrinatural_tfae
#print axioms DCAG.CategoricalPreliminaries.natTransCommShift_of_one
#print axioms DCAG.CategoricalPreliminaries.isTriangulated_rightAdjoint_and_isTrinatural
#print axioms
    DCAG.CategoricalPreliminaries.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit
#print axioms DCAG.CategoricalPreliminaries.commShiftIso_inv_eq_mate_of_isTrinatural_unit
#print axioms DCAG.CategoricalPreliminaries.isEquivalence_iff_exists_isTrinatural

-- Change of the generator and the `t`-structure of weak approximation data
-- (`TriangulatedCategories/WeakApproximability/GeneratorChange.lean`,
-- `TriangulatedCategories/WeakApproximability/TStructureEquivalence.lean`)
#print axioms DCAG.WeakApproximability.envelope_le_envelope_of_mem
#print axioms DCAG.WeakApproximability.triangEnvelope_le_boundedEnvelope
#print axioms DCAG.WeakApproximability.triangEnvelope_le_homVanishesBelow
#print axioms DCAG.WeakApproximability.exists_changeGenerator
#print axioms DCAG.WeakApproximability.WeakApproximationData.rebaseTStructure
#print axioms DCAG.WeakApproximability.coprod_shiftTail_shift
-- Neeman's preferred equivalence class
-- (`TriangulatedCategories/PreferredEquivalence/PreferredClass.lean`)
#print axioms DCAG.PreferredEquivalence.tStructureEquivalent_refl
#print axioms DCAG.PreferredEquivalence.tStructureEquivalent_symm
#print axioms DCAG.PreferredEquivalence.tStructureEquivalent_trans
#print axioms DCAG.PreferredEquivalence.inPreferredClass_of_compactlyGenerated
#print axioms
    DCAG.PreferredEquivalence.tStructureEquivalent_of_isClassicalGeneratorOnCompacts
-- The `t`-structure compactly generated by the generator of weak approximation data:
#print axioms DCAG.WeakApproximability.compactTStructure_le_zero
#print axioms DCAG.WeakApproximability.le_of_forall_hom_shift_neg_eq_zero
#print axioms DCAG.WeakApproximability.ge_of_hom_vanishing
#print axioms DCAG.WeakApproximability.inPreferredClass_of_weakApproximationData
#print axioms DCAG.WeakApproximability.Recollement.gluedTStructure
#print axioms DCAG.WeakApproximability.exists_weakApproximationData_at_compactlyGenerated
-- Direct sums indexed by a universe `w` independent of the Hom universe
-- (`TriangulatedCategories/WeakApproximability/{Compactness,Transport,PreferredClassTransport}.lean`):
#print axioms DCAG.WeakApproximability.isCompactAb_functor_obj_iff
#print axioms DCAG.WeakApproximability.isCompactAb_iff_preservesColimitsOfShape
#print axioms DCAG.WeakApproximability.isWeaklyApproximable_iff_of_equivalence
#print axioms DCAG.WeakApproximability.isZeroDetecting_functor_obj_iff
#print axioms DCAG.WeakApproximability.Recollement.transport
#print axioms DCAG.WeakApproximability.inPreferredClass_transport
#print axioms DCAG.WeakApproximability.inPreferredClass_transport_symm
#print axioms DCAG.WeakApproximability.ZeroSubcategory.isWeaklyApproximable
#print axioms DCAG.WeakApproximability.ZeroSubcategory.isZero
#print axioms DCAG.WeakApproximability.ZeroSubcategory.mem_distTriang
-- Seidel–Thomas, Proposition 2.10 (the twist along a spherical object),
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/SphericalTwist/`
#print axioms DCAG.Examples.SphericalTwist.exists_dual_family
#print axioms DCAG.Examples.SphericalTwist.bijective_comp_of_iso
#print axioms DCAG.Examples.SphericalTwist.hom_shift_neg_one_eq_zero
#print axioms DCAG.Examples.SphericalTwist.hom_eq_zero_of_distTriang
#print axioms DCAG.Examples.SphericalTwist.isIso_of_spanning
#print axioms DCAG.Examples.SphericalTwist.isEquivalence_of_spanning
#print axioms DCAG.Examples.SphericalTwist.EvaluationData.exists_iso_twist
#print axioms DCAG.Examples.SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily
#print axioms DCAG.Examples.SphericalTwist.isIso_shift_of_ne_zero
#print axioms DCAG.Examples.SphericalTwist.shiftHom_ne_zero
#print axioms DCAG.Examples.SphericalTwist.exists_comp_shiftHom
#print axioms DCAG.Examples.SphericalTwist.exists_shiftHom_comp
#print axioms DCAG.Examples.SphericalTwist.hom_shift_eq_zero
#print axioms DCAG.Examples.SphericalTwist.isSphericalFamily_shift
#print axioms DCAG.Examples.SphericalTwist.isEquivalence_twist
#print axioms DCAG.Examples.SphericalTwist.isEquivalence_twist_of_linear
#print axioms DCAG.Examples.SphericalTwist.existsUnique_desc_of_isColimit
-- General results on Mathlib's notions:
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
-- Used by Lan26k Lemma 6.14 (`Preliminaries/Topology/JacobsonSpace.lean`):
#print axioms JacobsonSpace.eq_of_forall_exists_isOpen
-- Lan26k Remark 2.3 (`Preliminaries/Topology/Sober.lean`):
#print axioms IsGenericPoint.eq_of_mem_irreducibleComponents
-- Lan26k Lemmas 6.7 and 6.8 (`TriangulatedCategories/OrthogonalDecomposition/`):
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isStableUnderRetracts
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isZero
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.map
#print axioms CategoryTheory.ObjectProperty.isIndecomposable_map_iff
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.existsUnique_equiv
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.of_isEmpty
#print axioms CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.of_unique
#print axioms Ideal.fg_span_singleton
-- The results that use Stacks 09SR and 09SN from AxiomMath are in
-- `DerivedCategoriesAndAlgebraicGeometrySpaces`; their
-- `#print axioms` lines are in `test/AuditSpaces.lean`.
#print axioms Submodule.notMem_span_image_compl_of_card_eq_spanFinrank
#print axioms Submodule.FG.exists_le_sup_span_range_and_notMem_sup_span
#print axioms Submodule.FG.exists_sumElim_le_sup_span_and_notMem_sup_span

-- LP26 Remarks 3.2(1), 4.9 and 5.1.
#print axioms DCAG.WeakApproximability.exists_distTriang_cones_comp
#print axioms DCAG.WeakApproximability.GluingSetup.nonempty_pLift_of_envelope
#print axioms DCAG.WeakApproximability.GluingSetup.exists_distTriang_of_stages
#print axioms DCAG.WeakApproximability.exists_distTriang_envelope_le_neg_one_of_le

-- LP26 Setup 4.4: the conclusions of Lemma 4.3(2)–(3) and the non-vacuity of the setup.
#print axioms DCAG.WeakApproximability.WeakApproximationData.monoBound
#print axioms DCAG.WeakApproximability.isZeroDetecting_of_retract
#print axioms DCAG.WeakApproximability.isZeroDetecting_shift
#print axioms DCAG.WeakApproximability.isZeroDetecting_leftAdjoint_obj
#print axioms DCAG.WeakApproximability.GluingSetup.G_compact
#print axioms DCAG.WeakApproximability.GluingSetup.G_isZeroDetecting
#print axioms DCAG.WeakApproximability.GluingSetup.tD_le_zero_eq_coprod

-- LP26 Definition 2.1 as a predicate on the triple, its monotonicity in the bound, and its
-- non-vacuity; Setup 4.4's positive bound.
#print axioms DCAG.WeakApproximability.IsWeakApproximationData.mono
#print axioms DCAG.WeakApproximability.WeakApproximationData.isWeakApproximationData_of_eq
#print axioms DCAG.WeakApproximability.ZeroSubcategory.isWeakApproximationData
#print axioms DCAG.WeakApproximability.GluingSetup.A_pos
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
-- `library/TriangulatedCategories/Generation/CompactObjects.lean`
#print axioms DCAG.CategoricalPreliminaries.factorsFinitelyOfSize_enlarge
#print axioms DCAG.CategoricalPreliminaries.small_nonzeroSupport
-- `library/TriangulatedCategories/WeakApproximability/AisleClosure.lean`
#print axioms DCAG.WeakApproximability.coprod_shiftTail_le
-- `library/TriangulatedCategories/WeakApproximability/HomVanishing.lean`
-- `library/TriangulatedCategories/WeakApproximability/CompactAb.lean`
#print axioms DCAG.WeakApproximability.isCompactAb_of_fullyFaithful
-- Sequences with first differences of polynomial growth, for [Lan26l] Lemma 5.4
-- (`library/Preliminaries/CommutativeAlgebra/PolynomialGrowth/ForwardDifference.lean`):
#print axioms Asymptotics.abs_le_add_mul_pow_succ_of_abs_sub_le
#print axioms Asymptotics.isBigO_pow_succ_of_isBigO_sub
-- More estimates on sequences; exact sequences of vector spaces, for [Lan26l] Lemma 5.4
-- (`library/Preliminaries/CommutativeAlgebra/PolynomialGrowth/ForwardDifference.lean`,
-- `library/Preliminaries/CommutativeAlgebra/LinearAlgebra/DimensionOfExact.lean`):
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
-- (`library/TriangulatedCategories/Mates/TwistedSum.lean`)
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twistedSum
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twistedSum_unit_comp
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twistedSum_counit_components
#print axioms DCAG.CategoricalPreliminaries.Adjunction.twistedShiftSum_counit_components
#print axioms DCAG.CategoricalPreliminaries.Adjunction.commShift_unipotent_hom
-- (`library/TriangulatedCategories/TwoCategory/TriangulatedOfFunctor.lean`)
#print axioms DCAG.CategoricalPreliminaries.Triang.homOf_F
#print axioms DCAG.CategoricalPreliminaries.Triang.hom₂Of_τ
#print axioms DCAG.CategoricalPreliminaries.Triang.isoOf_hom_τ
#print axioms DCAG.CategoricalPreliminaries.Triang.isoOf_inv_τ
#print axioms DCAG.CategoricalPreliminaries.Triang.adjunctionOf_unit_τ
-- (`library/Preliminaries/DerivedCategories/Modules/ResidueExtension.lean`)
#print axioms ModuleCat.projective_or_exists_retraction
#print axioms DerivedCategory.residueExtension
#print axioms DerivedCategory.residueExtension_ne_zero
#print axioms DerivedCategory.map_quotientPow_comp_residueExtension
#print axioms DerivedCategory.residueExtension_comp_map_quotientPow
#print axioms DerivedCategory.projective_or_nonempty_iso
#print axioms DerivedCategory.map_comp_residueExtension_eq_zero
#print axioms DerivedCategory.residueExtension_comp_map_eq_zero
-- (`library/Preliminaries/Categories/Adjunction/Biprod.lean`)
#print axioms CategoryTheory.Adjunction.biprod
#print axioms CategoryTheory.Adjunction.commShift_biprod
#print axioms CategoryTheory.Adjunction.rightAdjointObjIsoBiprod
-- (`library/Preliminaries/Categories/ExtendByZero.lean`)
#print axioms CategoryTheory.extendByZero_naturality
-- (`library/Preliminaries/Categories/ObjectProperty/FiniteSums.lean`)
#print axioms CategoryTheory.ObjectProperty.idSumFactors_of_finiteSums
#print axioms CategoryTheory.ObjectProperty.finiteSums_indecomposable
-- (`library/TriangulatedCategories/ObjectPropertyLiftShift.lean`)
#print axioms CategoryTheory.ObjectProperty.commShift_preimage_whiskeringRight
-- (`library/Preliminaries/HomologicalAlgebra/AdditiveCategories/BinaryBicone.lean`)
#print axioms CategoryTheory.Limits.BinaryBicone.isoOfIsBilimit_hom_fst
#print axioms CategoryTheory.Limits.BinaryBicone.isoOfIsBilimit_hom_snd
#print axioms CategoryTheory.Limits.BinaryBicone.commShift_isoOfIsBilimit_hom
-- (`library/Preliminaries/HomologicalAlgebra/AdditiveCategories/IdSumFactors.lean`)
#print axioms CategoryTheory.NatTrans.ofIdSumFactors
-- (`library/Preliminaries/DerivedCategories/Shift/ConjugateByEquivalence.lean`)
#print axioms CategoryTheory.Equivalence.exists_natTrans_shift_notMem
-- (`library/Preliminaries/DerivedCategories/Shift/ExtendByZero.lean`)
#print axioms CategoryTheory.exists_natTrans_shift_one
-- (`library/Preliminaries/DerivedCategories/Shift/ExtendFamily.lean`)
#print axioms CategoryTheory.NatTrans.ofShiftClosure
-- (`library/Preliminaries/DerivedCategories/Shift/MapShiftInverse.lean`)
#print axioms CategoryTheory.Functor.map_shiftFunctorCompIsoId_inv_comp_shift
-- (`library/Preliminaries/DerivedCategories/Shift/SignedShift.lean`)
#print axioms CategoryTheory.shift_app_eq_neg_app_shift
#print axioms CategoryTheory.shiftFunctorCompIsoId_inv_app_comp_shift
#print axioms CategoryTheory.shiftFunctorSignedCommShift
#print axioms CategoryTheory.isTriangulated_shiftFunctor
#print axioms CategoryTheory.commShift_shiftAdjunction
-- (`library/Preliminaries/DerivedCategories/Shift/SignedShiftComparison.lean`)
#print axioms CategoryTheory.Functor.commShift_commShiftIso_hom
#print axioms CategoryTheory.Functor.commShift_flipObjShiftIso
-- (`library/Preliminaries/CommutativeAlgebra/Module/HomQuotientPow.lean`)
#print axioms IsDiscreteValuationRing.length_linearMap_quotient_pow'
#print axioms IsDiscreteValuationRing.length_linearMap_quotient_pow
#print axioms IsDiscreteValuationRing.exists_mulPow_comp_eq
#print axioms IsDiscreteValuationRing.exists_comp_quotPow_eq
-- General lemmas for [Lan26l] §2.6 and Lemma 3.1
-- (`library/Preliminaries/CommutativeAlgebra/CategoryOfModules/RestrictScalars.lean`):
#print axioms ModuleCat.restrictScalarsSelfIsoQuotientKer
#print axioms ModuleCat.finite_restrictScalars_of_ringEquiv
-- (`library/Preliminaries/HomologicalAlgebra/ShortComplex/ModuleCatHomology.lean`):
#print axioms CategoryTheory.ShortComplex.annihilator_X₂_le_annihilator_homology
-- (`library/SchemeTheory/Schemes/Modules/Sheaf.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.globalSections
-- (`library/SchemeTheory/PropertiesOfSchemes/Noetherian.lean`):
#print axioms AlgebraicGeometry.isNoetherianRing_of_isOpenImmersion_spec
#print axioms AlgebraicGeometry.Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact
-- (`library/SchemeTheory/Schemes/Modules/ResidueField.lean`):
#print axioms AlgebraicGeometry.Scheme.fromSpecResidueField_preimage_eq_top
-- (`library/SchemeTheory/Schemes/ResidueField.lean`):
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
-- (`library/Preliminaries/CommutativeAlgebra/Annihilator.lean`):
#print axioms Ideal.map_algebraMap_le_annihilator_localizedModule
#print axioms Module.annihilator_le_annihilator_linearMap
-- (`library/Preliminaries/MoreOnAlgebra/Ext/FreeOfExt.lean`), [AJS23, Lemma 2.2]:
#print axioms ModuleCat.subsingleton_ext_one_iff_of_surjective
#print axioms Module.free_of_subsingleton_ext_residueField
#print axioms Module.subsingleton_ext_localizedModule_residueField
#print axioms Module.mem_freeLocus_of_subsingleton_ext_residueField
-- (`library/Preliminaries/CommutativeAlgebra/LocalRing/LengthRestrictScalars.lean`):
#print axioms Module.length_eq_length_residueField_mul_of_isFiniteLength
#print axioms Module.length_eq_length_residueField_mul
#print axioms Module.finrank_eq_finrank_residueField_mul
#print axioms Module.finrank_eq_finrank_residueField_mul_of_linearEquiv
#print axioms Module.finite_of_linearEquiv_of_length_ne_top
#print axioms CategoryTheory.Functor.eq_biprodDesc
#print axioms CategoryTheory.MorphismProperty.presheaf_of_forall_exists_comp_eq_iff
#print axioms SheafOfModules.homOfEq_eq
-- Noetherian schemes; adjoint equivalences; the unit and counit of mates
-- (`library/SchemeTheory/PropertiesOfSchemes/Noetherian.lean`,
-- `library/Preliminaries/Categories/Adjunction/`)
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
-- (`library/SchemeTheory/Schemes/OpenImmersionSpec.lean`):
#print axioms CommRingCat.flat_of_isOpenImmersion_specMap
#print axioms CommRingCat.isOpenImmersion_specMap_of_comp_eq
#print axioms CommRingCat.epi_of_isOpenImmersion_specMap
-- (`library/SchemeTheory/Schemes/OpenImmersionStalk.lean`):
#print axioms AlgebraicGeometry.IsOpenImmersion.nonempty_stalk_ringEquiv
-- (`library/SchemeTheory/Schemes/SectionsAlgebra.lean`):
#print axioms AlgebraicGeometry.Scheme.sectionsAlgebra
#print axioms AlgebraicGeometry.Scheme.isScalarTower_sectionsAlgebra
#print axioms AlgebraicGeometry.Scheme.flat_sectionsAlgebra
-- (`library/Preliminaries/CommutativeAlgebra/CategoryOfModules/RestrictScalarsSquare.lean`):
#print axioms ModuleCat.restrictScalarsSquareMap
#print axioms ModuleCat.restrictScalarsSquareMap_apply
-- (`library/Preliminaries/CommutativeAlgebra/Module/LocalizedExistsSMulMemRange.lean`):
#print axioms IsLocalizedModule.exists_smul_mem_range
-- (`library/Preliminaries/CommutativeAlgebra/LinearAlgebra/SymmetricAlgebraHomogeneousSpan.lean`):
#print axioms SymmetricAlgebra.homogeneousSpan
#print axioms SymmetricAlgebra.homogeneousSpan_le_iff
#print axioms SymmetricAlgebra.homogeneousSpanSum
#print axioms SymmetricAlgebra.mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.of_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.of_generator_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.ι_smul_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.smul_mem_homogeneousSpanSum
#print axioms SymmetricAlgebra.exists_homogeneous_span_eq_top
-- (`library/Preliminaries/CommutativeAlgebra/TensorProduct/LocalizationAway.lean`):
#print axioms IsLocalization.Away.tensorProduct_map
-- (`library/Preliminaries/CommutativeAlgebra/FiniteType.lean`):
#print axioms Algebra.FiniteType.exists_finset_subset_adjoin_eq_top
-- Bounded complexes with cohomology in a Serre class ([Lan26k, Lemma 4.2])
#print axioms CochainComplex.exists_quasiIso_forall_prop_X
-- Morphisms into a complex whose cohomology objects have no higher extensions ([Lan26k, Lemma 4.1])
#print axioms DerivedCategory.nonempty_hom_shift_equiv
#print axioms PrimeSpectrum.not_isClosed_of_forall_eq_zero
-- Lan26k Lemmas 6.7 and 6.8 (`TriangulatedCategories/OrthogonalDecomposition/`):
#print axioms CategoryTheory.ObjectProperty.isOrthogonalDecomposition_essImage
#print axioms CategoryTheory.Pretriangulated.isIndecomposable_of_exists_hom_ne_zero
-- Lan26k Lemmas 6.9 and 6.10, the abstract parts:
#print axioms CategoryTheory.Functor.isEquivalence_pi'_lift
#print axioms CategoryTheory.Adjunction.isIso_counit_app_of_isEquivalence_pi'
#print axioms ModuleCat.exists_hom_ne_zero_of_isField
#print axioms DCAG.BaseChange.FMCube.TensorPullPushData.nonempty_restrictTransform_iso
-- (`library/Preliminaries/DerivedCategories/ExtOfIso.lean`):
#print axioms CategoryTheory.Abelian.Ext.linearEquivOfIso
#print axioms CategoryTheory.Abelian.Ext.linearEquivOfIso_hom
-- (`library/Preliminaries/CommutativeAlgebra/Module/EquivOfSMul.lean`):
#print axioms LinearEquiv.ofSMulComm
#print axioms LinearEquiv.ofSMulComm_apply
-- (`library/Preliminaries/Categories/Adjunction/MatesHomEquiv.lean`):
#print axioms CategoryTheory.Adjunction.leftAdjointUniq_inv_app_comp_map_counit
#print axioms CategoryTheory.Adjunction.map_homEquiv_comp_mateEquiv_app
-- (`library/Preliminaries/DerivedCategories/Shift/AdjunctionHomEquiv.lean`):
#print axioms CategoryTheory.Adjunction.homEquiv_comp_map_comp_commShiftIso
-- (`library/Preliminaries/CommutativeAlgebra/Module/EquivArrowCongr.lean`):
#print axioms LinearEquiv.apply_arrowCongr_arrowCongr_symm
-- (`library/Preliminaries/CommutativeAlgebra/Module/LocalizedOfTensorProductEquiv.lean`):
#print axioms LinearEquiv.compMkOne_apply
#print axioms LinearEquiv.compMkOne_smul
#print axioms LinearEquiv.compMkOne_baseChange_trans
#print axioms IsLocalizedModule.powers_of_tensorProduct_linearEquiv
-- Categorical lemmas for [GL26b] Section 4:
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
-- (`library/Preliminaries/Categories/Bicategory/AdjunctionHomEquiv.lean`)
#print axioms CategoryTheory.Bicategory.Adjunction.comp_homEquiv₁
#print axioms CategoryTheory.Bicategory.Adjunction.comp_homEquiv₂
#print axioms DCAG.CategoricalPreliminaries.Bicategorical.conjugateEquiv_comp_eq
#print axioms DCAG.CategoricalPreliminaries.conjugateEquiv_comp_eq_matesHom
-- [GL26, Lemma 2.13]: given composition isomorphisms of the direct images
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.toPullPushDataOfPushComp
#print axioms DCAG.CategoricalPreliminaries.PullPseudofunctor.Restriction.pushIso_assoc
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
-- Categories whose objects are zero (`library/Preliminaries/Categories/Functor/IsZero.lean`)
#print axioms CategoryTheory.Functor.isEquivalence_of_forall_isZero
#print axioms CategoryTheory.Functor.isEquivalence_iff_of_forall_isZero_obj
-- The ring ℤ[√-3] ([Lan26g, Example 8.5],
-- `SingularityTheory/Examples/ArithmeticConic/Ring.lean`)
#print axioms DCAG.Examples.ArithmeticConic.eqn_mem_sq_iff
#print axioms DCAG.Examples.ArithmeticConic.eq_primeTwo_of_two_mem
#print axioms DCAG.Examples.ArithmeticConic.natCard_quotient_primeTwo
#print axioms DCAG.Examples.ArithmeticConic.natCard_quotient_span_five
-- The coordinate rings of a parabola and of a hyperbola
#print axioms MvPolynomial.quotientParabolaEquiv
#print axioms MvPolynomial.quotientHyperbolaEquiv
-- The transpose of an isomorphism along an adjunction
#print axioms CategoryTheory.Adjunction.isIso_unit_app_comp_map_of_isIso

-- Noetherian schemes; adjoint equivalences; the unit and counit of mates
-- (`library/SchemeTheory/PropertiesOfSchemes/Noetherian.lean`,
-- `library/Preliminaries/Categories/Adjunction/`)

-- `library/Preliminaries/CommutativeAlgebra/LinearAlgebra/BasisOfKernel.lean`
#print axioms Module.Basis.exists_basis_of_map_eq_sub
-- `library/Preliminaries/Categories/Functor/MapBijective.lean`
#print axioms CategoryTheory.Functor.map_bijective_congr
#print axioms CategoryTheory.Adjunction.map_bijective_of_isIso_unit
-- `library/Preliminaries/Categories/Adjunction/RestrictConjugate.lean`
#print axioms CategoryTheory.Adjunction.conjugateEquiv_restrictFullyFaithful_comp
-- `library/Preliminaries/Categories/Adjunction/UnitIso.lean`
#print axioms CategoryTheory.Adjunction.isIso_map_unit_iff_of_mates
#print axioms CategoryTheory.Adjunction.isIso_map_counit_iff_of_mates
#print axioms CategoryTheory.Adjunction.isIso_map_unit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_unit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_map_counit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_counit_ofNatIso_iff
#print axioms CategoryTheory.Adjunction.isIso_map_unit_counit_iff_of_mates_ofNatIso
-- `library/Preliminaries/Categories/Adjunction/Opposites.lean`
#print axioms CategoryTheory.Functor.adjunctionLeftOp
-- `Spec k[ε]` over `Spec k`,
-- `FourierMukaiTheory/Examples/DualNumberSpectrum.lean`
#print axioms DCAG.Examples.instIsFiniteDualNumberHom
-- `library/Preliminaries/Categories/Limits/PullbackComp.lean`
#print axioms CategoryTheory.Limits.pullback.isPullback_mapOfComp
-- `library/Preliminaries/CommutativeAlgebra/TrivSqZeroExt.lean`
#print axioms TrivSqZeroExt.instModuleFinite
#print axioms DualNumber.instIsNoetherianRing
-- `library/TriangulatedCategories/Generation/Generators.lean`
#print axioms CategoryTheory.ObjectProperty.prop_of_triangEnvelope_singleton_eq
-- `library/TriangulatedCategories/WeakApproximability/GeneratorBridge.lean`
#print axioms DCAG.WeakApproximability.rightOrthogonal_shiftClosure_singleton_iff
-- `library/TriangulatedCategories/WeakApproximability/GluingConverse.lean`
#print axioms DCAG.WeakApproximability.exists_weakApproximationData_of_setup
#print axioms DCAG.WeakApproximability.isWeaklyApproximable_of_setup
-- `library/TriangulatedCategories/WeakApproximability/CompactlyGeneratedTStructure.lean`
#print axioms DCAG.WeakApproximability.exists_aisle_triangle
#print axioms DCAG.WeakApproximability.ge_one_iff_of_compactlyGenerated
-- `library/TriangulatedCategories/WeakApproximability/CompactThick.lean`
#print axioms DCAG.WeakApproximability.isCompactAb_obj₃
#print axioms DCAG.WeakApproximability.isCompactAb_obj₂
#print axioms DCAG.WeakApproximability.isCompactAb_of_retract
#print axioms DCAG.WeakApproximability.isCompactAb_of_mem_triangEnvelope
-- `library/TriangulatedCategories/WeakApproximability/Bounds.lean`
#print axioms DCAG.WeakApproximability.exists_factor_step
#print axioms DCAG.WeakApproximability.le_of_distTriang_of_eq_comp
#print axioms DCAG.WeakApproximability.compactlyGenerated_le_of_le
#print axioms DCAG.WeakApproximability.le_compactlyGenerated_of_le
-- `library/TriangulatedCategories/WeakApproximability/CoprodRetract.lean`
#print axioms DCAG.WeakApproximability.mem_coprod_shiftTail_of_retract
#print axioms DCAG.WeakApproximability.coprod_shiftTail_biprod_eq_of_mem
-- `library/TriangulatedCategories/WeakApproximability/GluingNonVacuity.lean`
#print axioms DCAG.WeakApproximability.NonVacuity.trivialRecollement

-- [Lan26m] direct images along a proper morphism
-- (`library/SchemeTheory/PropertiesOfSchemes/NoetherianFromSpecStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.isAffine_and_isNoetherianRing_of_isPullback_fromSpecStalk
#print axioms AlgebraicGeometry.Scheme.exists_isPullback_fromSpecStalk_of_isOpenImmersion
#print axioms AlgebraicGeometry.Scheme.isLocallyNoetherian_of_isPullback_fromSpecStalk
-- (`library/Preliminaries/Categories/Adjunction/CounitQuotient.lean`):
#print axioms CategoryTheory.exists_mono_forall_hom_cokernel_eq_zero
#print axioms CategoryTheory.Adjunction.exists_cokernel_hom_isIso_map
-- (`library/TriangulatedCategories/ConservativeFunctor.lean`):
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
-- (`library/TriangulatedCategories/Mates/Components.lean`):
#print axioms DCAG.CategoricalPreliminaries.mate_app_eq_homEquiv
#print axioms DCAG.CategoricalPreliminaries.existsUnique_app_eq_homEquiv
#print axioms DCAG.CategoricalPreliminaries.map_mate_app_comp_counit
#print axioms DCAG.CategoricalPreliminaries.map_unit_comp_mate_app
#print axioms DCAG.CategoricalPreliminaries.isIso_mate_of_isEquivalence
-- (`library/Preliminaries/Categories/ObjectProperty/RetractDense.lean`):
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
-- (`library/Preliminaries/DerivedCategories/RestrictScalarsLinear.lean`):
#print axioms ModuleCat.mapDerivedCategory_restrictScalars_map_smul_id
#print axioms ModuleCat.map_smul_id_of_adjunction_restrictScalars
-- (`library/Preliminaries/DerivedCategories/HomotopyCategory/MappingConeInvRotate.lean`):
#print axioms CochainComplex.mappingCone.triangle_invRotate_mor₁_f
#print axioms DerivedCategory.mapTriangle_invRotate_mor₁
-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientRoof.lean`):
#print axioms CategoryTheory.ObjectProperty.rightFraction_map_eq_iff
#print axioms CategoryTheory.ObjectProperty.exists_rightFraction_map_eq
-- (`library/TriangulatedCategories/UnitCone.lean`):
#print axioms CategoryTheory.Adjunction.exists_map_eq_of_isIso_map
#print axioms CategoryTheory.Adjunction.eq_zero_of_distinguished_unit
-- (`library/SchemeTheory/LimitsOfSchemes/AffineLimit.lean`):
#print axioms AlgebraicGeometry.Scheme.nonempty_isLimit_of_isColimit_Γ
-- (`library/TriangulatedCategories/TStructure/CohomologyDevissage.lean`):
#print axioms CategoryTheory.Triangulated.TStructure.prop_of_bounded_of_forall_cohomology
#print axioms CategoryTheory.Triangulated.TStructure.prop_cohomology_of_bounded_of_forall_ne
-- (`library/Preliminaries/Categories/Comma/ArrowZero.lean`):
#print axioms CategoryTheory.Arrow.eq_zero_of_iso
-- (`library/Preliminaries/CommutativeAlgebra/MonoidAlgebra/Localization.lean`):
#print axioms AddMonoidAlgebra.isLocalization_away_mapDomainRingHom
-- (`library/SchemeTheory/MorphismsOfSchemes/SeparatedOpenCover.lean`):
#print axioms AlgebraicGeometry.IsSeparated.of_isClosedImmersion_mapDesc
-- (`library/Preliminaries/ConvexGeometry/DoubleDescription.lean`):
#print axioms PointedCone.halfSpaceGenerators
#print axioms PointedCone.nonneg_of_mem_hull_halfSpaceGenerators
#print axioms PointedCone.mem_hull_and_nonneg_iff
#print axioms AddSubmonoid.exists_finset_dual_forall_nonneg_iff
-- (`library/Preliminaries/ConvexGeometry/ExposedFace.lean`):
#print axioms PointedCone.IsFaceOf.of_forall_mem_iff
#print axioms PointedCone.IsFaceOf.exists_subset_forall_mem_iff
#print axioms PointedCone.IsFaceOf.finite_setOf
-- (`library/Preliminaries/ConvexGeometry/FiniteUnion.lean`):
#print axioms PointedCone.exists_forall_mem_of_forall_exists_mem
-- (`library/SchemeTheory/ToricSchemes/Fans/Basic.lean`):
#print axioms DCAG.Toric.characterPairing_tmul
#print axioms DCAG.Toric.mem_dualMonoid
#print axioms DCAG.Toric.dualMonoid_anti
#print axioms DCAG.Toric.mem_signedHalfSpace
#print axioms DCAG.Toric.mem_signedHalfSpace_one
#print axioms DCAG.Toric.mem_signedHalfSpace_neg_one
#print axioms DCAG.Toric.mem_signedHalfSpace_zero
#print axioms DCAG.Toric.mem_cutFan
-- (`library/SchemeTheory/ToricSchemes/Fans/Cone.lean`):
#print axioms DCAG.Toric.IsRationalCone.exists_finset_mem_dualMonoid_iff
#print axioms DCAG.Toric.ext_characterPairing
#print axioms DCAG.Toric.exists_finset_mem_hull_iff_forall_nonneg
#print axioms DCAG.Toric.exists_finset_mem_hull_iff_forall_nonneg'
#print axioms DCAG.Toric.isRationalCone_iff
#print axioms DCAG.Toric.IsRationalCone.inf_signedHalfSpace
#print axioms DCAG.Toric.IsRationalCone.isFaceOf_iff
#print axioms DCAG.Toric.IsRationalCone.of_isFaceOf
#print axioms DCAG.Toric.IsRationalCone.fg_dualMonoid
#print axioms DCAG.Toric.IsFan.inf_mem
#print axioms DCAG.Toric.IsFan.isFaceOf_of_le
#print axioms DCAG.Toric.IsRationalCone.isFan_setOf_isFaceOf
#print axioms DCAG.Toric.IsRationalCone.mem_dualMonoid_inf_iff
#print axioms DCAG.Toric.IsRationalCone.isLocalization_away_dualMonoid
#print axioms DCAG.Toric.IsRationalCone.exists_nsmul_sub_nsmul_mem_dualMonoid
#print axioms DCAG.Toric.coe_dualMonoid_inf_signedHalfSpace_zero
#print axioms DCAG.Toric.dualMonoid_eq_inf
#print axioms DCAG.Toric.IsRationalCone.exists_mem_dualMonoid_neg_mem
#print axioms DCAG.Toric.IsRationalCone.dualMonoid_inf
-- (`library/SchemeTheory/ToricSchemes/Fans/CutFan.lean`):
#print axioms DCAG.Toric.signedHalfSpace_neg
#print axioms DCAG.Toric.cutFan_neg
#print axioms DCAG.Toric.IsRefinement.trans
#print axioms DCAG.Toric.IsFan.exists_inf_signedHalfSpace_eq
#print axioms DCAG.Toric.isFan_cutFan
#print axioms DCAG.Toric.isRefinement_cutFan
#print axioms DCAG.Toric.mem_foldl_cutFan
#print axioms DCAG.Toric.IsRefinement.exists_mem_le
#print axioms DCAG.Toric.IsRefinement.exists_foldl_cutFan_eq
-- (`library/SchemeTheory/ToricSchemes/Fans/Defs.lean`):
#print axioms DCAG.Toric.characterPairing
#print axioms DCAG.Toric.IsRationalCone
#print axioms DCAG.Toric.IsFan
#print axioms DCAG.Toric.IsRefinement
#print axioms DCAG.Toric.dualMonoid
#print axioms DCAG.Toric.signedHalfSpace
#print axioms DCAG.Toric.cutFan
#print axioms DCAG.Toric.affineToricScheme
#print axioms DCAG.Toric.affineToricMap
-- (`library/SchemeTheory/ToricSchemes/Affine.lean`):
#print axioms DCAG.Toric.affineToricMap_refl
#print axioms DCAG.Toric.affineToricMap_comp
#print axioms DCAG.Toric.affineToricMap_mem_basicOpen_iff
#print axioms DCAG.Toric.IsRationalCone.isOpenImmersion_affineToricMap
#print axioms DCAG.Toric.IsRationalCone.opensRange_affineToricMap
#print axioms DCAG.Toric.IsRationalCone.exists_affineToricMap_eq
-- (`library/SchemeTheory/ToricSchemes/Basic.lean`):
#print axioms DCAG.Toric.isPullback_affineToricScheme
#print axioms DCAG.Toric.toricScheme.affineToricMap_ι
#print axioms DCAG.Toric.toricScheme.ι_affineToricMap_apply
#print axioms DCAG.Toric.toricScheme.hom_ext
#print axioms DCAG.Toric.toricScheme.ι_desc
#print axioms DCAG.Toric.toricScheme.ι_toSpec
#print axioms DCAG.Toric.toricScheme.opensRange_ι_mono
#print axioms DCAG.Toric.toricScheme.opensRange_ι_inf
#print axioms DCAG.Toric.affineBaseChange
#print axioms DCAG.Toric.affineToricMap_affineBaseChange
#print axioms DCAG.Toric.isPullback_affineToricMap_affineBaseChange
#print axioms DCAG.Toric.toricScheme.baseChange
#print axioms DCAG.Toric.toricScheme.ι_baseChange
#print axioms DCAG.Toric.toricScheme.isPullback_affineBaseChange_ι
#print axioms DCAG.Toric.toricScheme.isPullback_baseChange
#print axioms DCAG.Toric.toricScheme.exists_ι_eq
#print axioms DCAG.Toric.toricScheme.iSup_opensRange_ι
#print axioms DCAG.Toric.toricScheme.openCover
#print axioms DCAG.Toric.toricScheme.isPullback_affineToricMap_ι
#print axioms DCAG.Toric.toricScheme.isSeparated_toSpec
#print axioms DCAG.Toric.toricScheme.locallyOfFiniteType_toSpec
#print axioms DCAG.Toric.toricScheme.compactSpace
#print axioms DCAG.Toric.toricScheme.quasiCompact_toSpec
-- (`library/SchemeTheory/ToricSchemes/Defs.lean`):
#print axioms DCAG.Toric.affineToricFunctor
#print axioms DCAG.Toric.isOpenImmersion_affineToricFunctor_map
#print axioms DCAG.Toric.isLocallyDirected_affineToricFunctor
#print axioms DCAG.Toric.small_of_isFan
#print axioms DCAG.Toric.toricScheme
#print axioms DCAG.Toric.toricScheme.ι
#print axioms DCAG.Toric.toricScheme.isOpenImmersion_ι
#print axioms DCAG.Toric.toricScheme.desc
#print axioms DCAG.Toric.toricScheme.toSpec
-- (`library/SchemeTheory/ToricSchemes/Refinement.lean`):
#print axioms DCAG.Toric.affineToricMap_comp_ι_eq
#print axioms DCAG.Toric.IsRefinement.existsUnique_hom
#print axioms DCAG.Toric.toricScheme.map
#print axioms DCAG.Toric.toricScheme.ι_map
#print axioms DCAG.Toric.toricScheme.eq_map
#print axioms DCAG.Toric.toricScheme.map_preimage_opensRange_ι
#print axioms DCAG.Toric.toricScheme.map_comp_map
#print axioms DCAG.Toric.toricScheme.map_toSpec
#print axioms DCAG.Toric.toricScheme.map_baseChange
#print axioms DCAG.Toric.toricScheme.isPullback_baseChange_map
-- (`library/Preliminaries/Categories/Adjunction/SplitUnit.lean`):
#print axioms CategoryTheory.IsSplitMono.comp
#print axioms CategoryTheory.NatTrans.isSplitMono_app_of_iso
#print axioms CategoryTheory.Adjunction.isSplitMono_unit_app_of_isSplitMono
#print axioms CategoryTheory.Adjunction.exists_comp_eq_of_isSplitMono_unit_app
#print axioms CategoryTheory.Adjunction.map_map_eq_zero
-- (`library/TriangulatedCategories/Subcategory.lean`):
#print axioms CategoryTheory.ObjectProperty.prop_iff_of_trW
-- (`library/Preliminaries/DerivedCategories/MapSingle.lean`):
#print axioms CategoryTheory.Functor.comp_eq_map_of_eq
#print axioms CategoryTheory.Functor.mapDerivedCategory_map_mkHomFromSingle
-- (`library/Preliminaries/Categories/Adjunction/Square.lean`):
#print axioms CategoryTheory.Adjunction.exists_iso_homEquiv_symm_comp
#print axioms CategoryTheory.Adjunction.isIso_map_homEquiv_symm
#print axioms CategoryTheory.Adjunction.exists_iso_map_comp_eq_of_square
#print axioms CategoryTheory.Adjunction.epi_and_exists_comp_eq_of_isIso_homEquiv_symm
#print axioms CategoryTheory.Functor.isIso_map_of_comp_eq
-- (`library/TriangulatedCategories/ShiftFactorization.lean`):
#print axioms CategoryTheory.Pretriangulated.exists_shift_triangle_and_factorization
#print axioms CategoryTheory.Triangulated.TStructure.shift_map_comp_eq_zero
-- (`library/SchemeTheory/ToricSchemes/Fans/CutAlgebra.lean`):
#print axioms DCAG.Toric.inf_signedHalfSpace_zero_le
#print axioms DCAG.Toric.exists_map_sub_map_eq
#print axioms DCAG.Toric.existsUnique_map_eq_and_map_eq
#print axioms DCAG.Toric.IsRationalCone.finite_eval₂RingHom
#print axioms DerivedCategory.map_commShiftIso_comp_shiftIso_comp_factors
#print axioms CategoryTheory.Functor.commShift_leftDerivedCounit
#print axioms CategoryTheory.Functor.map_shiftIso_comp_of_factors
#print axioms CategoryTheory.Functor.CommShift.map_ofComp_hom_app_comp
-- (`library/Preliminaries/CommutativeAlgebra/Trace/IdempotentLift.lean`):
#print axioms PrimeSpectrum.exists_isIdempotentElem_of_isArtinianRing
#print axioms exists_trace_notMem_maximalIdeal
-- (`library/Preliminaries/CommutativeAlgebra/Trace/Pi.lean`):
#print axioms Algebra.existsUnique_forall_eq_trace_mul
-- (`library/Preliminaries/CommutativeAlgebra/Trace/IdempotentLift.lean`):
#print axioms Algebra.trace_ne_zero_of_isIdempotentElem
#print axioms Algebra.trace_eq_zero_of_isNilpotent
-- (`library/Preliminaries/CommutativeAlgebra/Trace/Pi.lean`):
#print axioms Algebra.trace_pi_single

-- (`library/Preliminaries/DerivedCategories/SingleUniqueness.lean`):
#print axioms DerivedCategory.nonempty_iso_of_singleFunctor_shift_iso
-- (`library/SchemeTheory/Schemes/SpecToStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_comp
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_comp_specMap
#print axioms AlgebraicGeometry.Scheme.Hom.specMap_specToStalk
#print axioms AlgebraicGeometry.Scheme.Hom.isUnit_specToStalk_iff
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_id
#print axioms AlgebraicGeometry.Scheme.Hom.appLE_germ
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk_stalkSpecializes
#print axioms AlgebraicGeometry.Scheme.Hom.exists_specToStalk_mul_eq
#print axioms AlgebraicGeometry.Scheme.Hom.isLocalHom_specToStalk
-- (`library/Preliminaries/CommutativeAlgebra/DiscreteValuationRing/Dominated.lean`):
#print axioms RingEquiv.addVal_apply
#print axioms RingHom.HasDenominator.ringEquiv_comp
#print axioms RingHom.HasDenominator.surjective
#print axioms RingHom.HasDenominator.exists_lt
-- (`library/SchemeTheory/Schemes/SpecToStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.specToStalk
-- (`library/Preliminaries/CommutativeAlgebra/DiscreteValuationRing/Dominated.lean`):
#print axioms RingHom.HasDenominator
-- (`library/Preliminaries/Categories/Limits/AddCommGrp.lean`):
#print axioms CategoryTheory.Functor.instPreservesLimitForgetAddCommGrpCat
-- (`library/Preliminaries/Categories/Limits/FunctorToTypes.lean`):
#print axioms CategoryTheory.Functor.instHasLimitPairType
