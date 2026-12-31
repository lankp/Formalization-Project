/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Statement check for `DerivedCategoriesAndAlgebraicGeometryFull`

The pinned statements of `DerivedCategoriesAndAlgebraicGeometryFull`.  Checked by
`scripts/check_statements.sh --full`
against `results/statement-baseline-full.txt`; it needs `lake build
DerivedCategoriesAndAlgebraicGeometryFull`, so it is
separate from the `--spaces` check.
-/

@[expose] public section
#check @DCAG.AlgebraicSpace.Dqc_isTriangulated
#check @DCAG.AlgebraicSpace.dqcZ_compactlyGenerated
#check @DCAG.BaseChange.isIso_alpha_app_of_isFlat
#check @DCAG.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc
#check @DCAG.BaseChange.flatBaseChangePulled
#check @DCAG.BaseChange.flatBaseChangeLeftQc_of_isFlat
#check @DCAG.BaseChange.isIso_beta_app_of_isFlat
#check @DCAG.BaseChange.isIso_beta_app_of_qcqs
#check @DCAG.BaseChange.isIso_alpha_app_id
#check @DCAG.BaseChange.isIso_beta_app_id
#check @DCAG.WeakApproximability.exists_hom_obj_shift_eq_zero_of_isCompactObject
#check @DCAG.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject
#check @DCAG.WeakApproximability.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ
#check @DCAG.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject_dqcZ
#check @DCAG.WeakApproximability.push_of_isOpenImmersion
#check @DCAG.WeakApproximability.push_of_isOpenImmersion_supported
#check @DCAG.WeakApproximability.standardMinusC_iff_isPseudoCoherent
#check @DCAG.WeakApproximability.standardMinusC_iff_of_isNoetherian
#check @DCAG.WeakApproximability.standardBoundedC_iff_of_isNoetherian
#check @DCAG.WeakApproximability.exists_standardMinusC_iff_derivedCategoryBMinus_coh
#check @DCAG.WeakApproximability.exists_standardBoundedC_iff_derivedCategoryBBounded_coh
#check @DCAG.WeakApproximability.satisfiesWA_of_isElementaryDistinguishedSquare
#check @DCAG.WeakApproximability.exists_recollement_dqcZ_of_isOpenImmersion
#check @DCAG.WeakApproximability.isIso_edsAdj_unit_counit_and_tExact
#check @DCAG.WeakApproximability.isBounded_pullZ_iff_and_isBounded_pushZ_edsEtaleMap
#check @DCAG.WeakApproximability.exists_bigFppfSite_isAffine_nonempty_terminalObj
#check @DCAG.WeakApproximability.satisfiesStandardWA_of_isElementaryDistinguishedSquare
#check @DCAG.WeakApproximability.satisfiesStandardWA_of_qcqs
#check @DCAG.WeakApproximability.locallySmall_D
#check @DCAG.WeakApproximability.locallySmall_dqcZ
#check @DCAG.WeakApproximability.locallySmall_qcohDerived
#check @DCAG.WeakApproximability.exists_hom_shift_eq_zero_of_recollement_dqcZ
#check @DCAG.WeakApproximability.isCoherent_dqcZ_of_isNoetherianSpace
#check @DCAG.WeakApproximability.isCoherent_dqcZ_of_isNoetherianSpace_nonVacuity
#check @DCAG.WeakApproximability.exists_isCoherent_dqcZ_int
#check @DCAG.WeakApproximability.inPreferredClass_standardTStructure
#check @DCAG.WeakApproximability.inPreferredClass_standardTStructure_of_qcqs
#check @DCAG.WeakApproximability.minusC_boundedC_eq_standard
#check @DCAG.WeakApproximability.minusC_boundedC_eq_standard_of_qcqs
#check @DCAG.AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective
#check @DCAG.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective
#check
  @DCAG.AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
#check @DCAG.AlgebraicSpace.tfae_isZero_pull
#check @DCAG.AlgebraicSpace.isQuasiAffineHom_of_comp_of_diagonal
#check @DCAG.AlgebraicSpace.isZero_of_isZero_push_of_factorization
#check @DCAG.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom
#check @DCAG.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom
#check @DCAG.AlgebraicSpace.tensorQcRightQcHomAdj
#check @DCAG.AlgebraicSpace.tensorQcRightAdjointIsoQcHom
#check @DCAG.AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent
#check @DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_coheratorAdj_of_perf
#check @DCAG.RelativelyQuasiPerfect.pushQcQcHomUpperTimesIso
#check @DCAG.RelativelyQuasiPerfect.pushQcQcHomUpperTimesIsoApp
#check @DCAG.RelativelyQuasiPerfect.isQuasiPerfect_tensorObj_of_perf
#check @DCAG.RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE
#check @DCAG.RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_structureQcObj
#check @DCAG.AlgebraicSpace.isCoherentOnSite_homology_smallEtaleDerivedSheafHom
#check @DCAG.AlgebraicSpace.isPseudoCoherent_smallEtaleDerivedSheafHom
#check @DCAG.RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj
#check @DCAG.RelativelyQuasiPerfect.dbCoh_sheafHomObj_upperTimes_structureQcObj
#check @DCAG.RelativelyQuasiPerfect.isZero_iff_isZero_push_tensorObj
#check @DCAG.RelativelyQuasiPerfect.exists_isGE_upperShriek_obj
#check @DCAG.RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj
#check @DCAG.BaseChange.isRelativelyPerfect_of_transformOver_preserves_dbCoh
#check @DCAG.RelativelyQuasiPerfect.upperTimes_id_structureSheaf_coh
#check @DCAG.BaseChange.isQuasiPerfect_of_isRelativelyPerfect
#check @DCAG.BaseChange.exists_isGE_iff_hom_shift_eq_zero
#check @DCAG.BaseChange.exists_isLE_iff_hom_shift_neg_eq_zero
#check @DCAG.BaseChange.isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect
#check @DCAG.BaseChange.isTorIndependentSquare_cube_faces_of_isFlatHom
#check @DCAG.BaseChange.dbCohSupported_push_of_isProper
#check @DCAG.BaseChange.isRelPerfOver_and_isZero_fibreTransform_of_notMem
#check @DCAG.BaseChange.transformOver_preserves_dbCoh_of_isRelativelyPerfect
#check @DCAG.AlgebraicSpace.pull_mem_dqc_supportedOn_preimage
#check @DCAG.AlgebraicSpace.push_mem_dqc_supportedOn
#check
    @DCAG.AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom
#check @DCAG.PreferredEquivalence.pec_of_isElementaryDistinguishedSquare
#check @DCAG.PreferredEquivalence.pec_of_qcqs
#check @DCAG.RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj
#check @DCAG.RelativelyQuasiPerfect.exists_isCompactGeneratorQc
#check @DCAG.AlgebraicSpace.isIso_sheafHomPullbackMap_of_hasFiniteTorDimension
#check @DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_of_isPseudoCoherent
#check @DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent
#check @DCAG.Perfectness.dbqc_push_representative
#check @DCAG.Perfectness.dbqc_push_representative_structureDerived
#check @DCAG.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push
#check @DCAG.Perfectness.hasFiniteFlatDimension_of_perf
#check @DCAG.Perfectness.tensorPointBounded_of_hasFiniteFlatDimension
#check @DCAG.Perfectness.fibreBounded_of_tensorPointBounded
#check @DCAG.Perfectness.homBounded_of_perf
#check @DCAG.Perfectness.homPointBounded_of_homBounded
#check @DCAG.Perfectness.isPerfect_iff_fibreUniformlyBoundedBelow
#check @DCAG.Perfectness.homBounded_of_fibreUniformlyBoundedBelow
#check @DCAG.Perfectness.isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint
#check @DCAG.Perfectness.perf_of_fibreBounded
#check @DCAG.Perfectness.perf_iff_fibreBounded
#check @DCAG.Perfectness.perf_of_tensorPointBounded
#check @DCAG.Perfectness.homBounded_of_fibreBounded
#check @DCAG.Perfectness.perf_of_homPointBounded
#check @DCAG.Perfectness.perf_of_homBounded
#check @DCAG.Perfectness.perf_iff_exists_isEtalePresentation_perf_pull
#check @DCAG.Perfectness.perf_iff_forall_isEtalePresentation_perf_pull
#check @DCAG.Perfectness.isPseudoCoherent_iff_isPseudoCoherent_pull
#check @DCAG.Perfectness.exists_dbCoh_pull_iff_forall_dbCoh_pull
#check @DCAG.Perfectness.perf_of_perf_pull_of_flat_surjective
#check @DCAG.RelativelyPerfect.dbqc_of_isRelativelyPerfect
#check @DCAG.RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated
#check @DCAG.RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom
#check @DCAG.RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom
#check @DCAG.RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback
#check @DCAG.RelativelyPerfect.isRelativelyPerfect_of_flatLocally
#check @DCAG.RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally
#check @DCAG.RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated
#check @DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_iff_isRelativelyPerfect
#check @DCAG.RelativelyPerfect.relativePerfectness_tfae
#check @DCAG.Duality.chi
#check @DCAG.Duality.chi_naturality
#check @DCAG.Duality.isIso_chi_of_perf
#check @DCAG.Duality.isIso_chi_of_perf_of_isNoethSepFpHom
#check @DCAG.Duality.sigma
#check @DCAG.Duality.sigma_naturality
#check @DCAG.Duality.isIso_sigma_of_perf
#check @DCAG.Duality.isIso_chi_and_isIso_sigma_of_perf
#check @DCAG.Duality.upperTimesBaseChange
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isAffine
#check @DCAG.Mates.isIso_theta_of_torIndep
#check @DCAG.Mates.isIso_theta_of_isEtale
#check @DCAG.Mates.isIso_theta_of_isFlat
#check @DCAG.Mates.isIso_theta_iff_isIso_upperTimesXi
#check @DCAG.Mates.isIso_upperTimesXi_of_torIndep
#check @DCAG.Mates.isPullback_and_torIndep_vert_comp
#check @DCAG.Mates.beta_vert_comp_qc
#check @DCAG.Mates.isPullback_and_torIndep_and_beta_vert_comp
#check @DCAG.Mates.nonempty_sp
#check @DCAG.Mates.isIso_theta_of_isEtale_id
#check @DCAG.Mates.torIndep_and_isIso_theta_and_isIso_upperTimesXi_id
#check @DCAG.Mates.isPullback_and_torIndep_vert_comp_id
#check @DCAG.RelativelyQuasiPerfect.isQuasiPerfect_sheafHomObj_upperTimes_of_perf
#check
    @DCAG.RelativelyQuasiPerfect.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom
#check @DCAG.AlgebraicSpace.mem_supportOfSheaf_iff_mem_support_sections
#check @DCAG.AlgebraicSpace.sectionsHomologyIso
#check @DCAG.AlgebraicSpace.isZero_pull_chartRepresentative_iff
#check @DCAG.AlgebraicSpace.fgHomology_chartSections
#check @DCAG.AlgebraicSpace.supp_eq_derivedFibreSupport
#check @DCAG.AlgebraicSpace.isZero_pull_iff_of_point_eq
#check @DCAG.AlgebraicSpace.derivedFibreSupport_eq
#check @DCAG.Perfectness.isPerfect_localization_of_fibre
#check @DCAG.Perfectness.isBounded_fibre_of_isPerfect_localization
#check @DCAG.Perfectness.isZero_homology_pull_chartRepresentative_iff
#check @DCAG.Perfectness.exists_chart_generalization
#check @DCAG.AlgebraicSpace.exists_isClosedPt_mem_closure
#check @DCAG.Perfectness.exists_dbCoh_pull_iff_forall_generalization
#check @DCAG.Perfectness.perf_of_fibreBoundedSomeClosed
#check @DCAG.Perfectness.perf_of_fibreBoundedClosed
#check @DCAG.Mates.pullMonoidal
#check @DCAG.Mates.pullQcMonoidal
#check @DCAG.BaseChange.pullQcMonoidal_δ_hom
#check @DCAG.Mates.dqcRestriction_pull_isTriangulated
#check @DCAG.Mates.dqcRestriction_push_isTriangulated
#check @DCAG.Mates.dqcRestriction_adj_commShift
#check @DCAG.Mates.dqcRestriction_pullComp_hom_commShift
#check @DCAG.Mates.dqcRestriction_pullId_hom_commShift
#check @DCAG.Mates.dqc_pushComp_hom_commShift
#check @DCAG.Mates.dqc_pushId_hom_commShift
#check @DCAG.BaseChange.mateEquiv_alphaQc_eq_betaQc
#check @DCAG.BaseChange.counitSquare_alphaQc_betaQc
#check @DCAG.BaseChange.unitSquare_alphaQc_betaQc
#check @DCAG.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
#check @DCAG.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_id
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isIso
#check @DCAG.Duality.upperShriekIsoOfHom
#check @DCAG.Duality.exists_dominating_compactification
#check @DCAG.Duality.nonempty_upperShriek_iso
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale
#check @DCAG.Duality.rho
#check @DCAG.Duality.isIso_rho_app_of_dplusQc
#check @DCAG.Duality.shriekBaseChange
#check @DCAG.Duality.isIso_shriekBaseChange_app_of_isEtale
#check @DCAG.Duality.isIso_shriekBaseChange_app_of_isOpenImmersion
#check @DCAG.Duality.exists_kill
#check @DCAG.Duality.exists_kill_open
#check @DCAG.Duality.exists_annihilator
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isClosed
#check @DCAG.Duality.isIso_rho_app_of_isProper
#check @DCAG.Mates.torIndependent_of_isZero_homology
#check @DCAG.Mates.pushStructureIso
#check @DCAG.Mates.isZero_homology_of_iso
#check @DCAG.Mates.torIndependent_of_thetaIsoAtStructure
#check @DCAG.Perfectness.isBounded_of_perf
#check @DCAG.Perfectness.perf_iff_dbqc_of_representative
#check @DCAG.Perfectness.isOpen_setOf_exists_represents_perf_pull
#check @DCAG.Perfectness.perfectLocus_eq_forall
#check @DCAG.Duality.hom_eq_zero_of_supported
#check @DCAG.Duality.isZero_upperTimes_of_range_subset
#check @DCAG.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#check @DCAG.Duality.isIso_rho_app_of_isProper_comp
#check @DCAG.Mates.nonempty_chartData
#check @DCAG.Mates.essentialDensity
#check @DCAG.Mates.torIndep_of_isIso_theta
#check @DCAG.BaseChange.isClosedImmersion_residueRep
#check @DCAG.BaseChange.isPseudoCoherent_push_unit
#check @DCAG.BaseChange.perf_iff_forall_dbCoh_tensorObj_push_residueRep
#check @DCAG.Mates.exactPairingDqc
#check @DCAG.Mates.pullQcBraided
#check @DCAG.RelativelyQuasiPerfect.isIso_tensorComparisonQc_of_perf
#check
    @DCAG.RelativelyQuasiPerfect.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom
#check @DCAG.RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect
#check @DCAG.Duality.pullQcIdIso
#check @DCAG.Duality.selfFibreFstIso
#check @DCAG.Duality.selfFibreSndIso
#check @DCAG.Duality.nonempty_compactification
#check @DCAG.Duality.qcqs_compactification_space
#check @DCAG.Duality.nonempty_rhoData
#check @DCAG.AlgebraicSpace.dplusCoh_pull_of_isFlat
#check @DCAG.AlgebraicSpace.derivedCategoryBBounded_coh_pull_of_isFlat
#check @DCAG.AlgebraicSpace.dplusCoh_of_pull_chart
#check @DCAG.AlgebraicSpace.derivedCategoryBBounded_coh_of_pull_chart
#check @DCAG.BaseChange.isRelPerfOver_of_faithfullyFlat_baseChangeKernel
#check @DCAG.BaseChange.fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom
#check @DCAG.BaseChange.isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres
#check @DCAG.BaseChange.isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres
#check @DCAG.BaseChange.isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel
#check @DCAG.BaseChange.isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel
#check @DCAG.BaseChange.transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect
#check @DCAG.BaseChange.exists_representative_isPseudoCoherent_push_structureDerived
#check @DCAG.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh
#check @DCAG.BaseChange.isRelativelyPerfect_tfae
#check @DCAG.BaseChange.isRelPerfOver_baseChangeKernel_tfae
#check @DCAG.BaseChange.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace
#check @DCAG.BaseChange.isRelativelyPerfect_iff_transformOver_preserves
#check @DCAG.BaseChange.isRelativelyPerfect_iff_transformOver_preserves_dbCoh
#check @DCAG.Openness.isOpen_relPerfLocusFst
#check @DCAG.Openness.isOpen_relPerfLocusSnd
#check @DCAG.RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor
#check @DCAG.Equivalence.isIso_mateEquiv_symm_alphaQc
#check @DCAG.Duality.derivedCategoryBPlus_twistedInverseImage_of_isProper
#check @DCAG.WeakApproximability.isZero_representedZariskiPullback_iff
#check @DCAG.Duality.coh_iff_isCoherent
#check @DCAG.Duality.coh_representedZariskiPullback_iff
#check @DCAG.Duality.coh_of_iso
#check @DCAG.Reflexivity.dplusCoh_of_iso
#check @DCAG.Duality.dplusCoh_representedDuality_iff
#check @DCAG.Duality.dplusCoh_representedRightAdjoint
#check @DCAG.Duality.exists_isOpenImmersion_isProper_of_isAffine
#check @DCAG.Duality.exists_siteCompactification_of_isAffine
#check @DCAG.Duality.exists_compactification_dplusCoh_upperShriek
#check @DCAG.Duality.dplusQc_upperShriek
#check @DCAG.Duality.exists_affine_surjective_chart
#check @DCAG.Duality.exists_noetherian_chart
#check @DCAG.Duality.nonempty_compactification_p_comp_j
#check @DCAG.Duality.exists_compactification_dplusCoh_upperShriek_upperShriek
#check @DCAG.Duality.dplusCoh_upperShriek_obj_of_isAffine
#check @DCAG.Duality.dplusCoh_upperShriek_obj
#check @DCAG.Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek
#check @DCAG.BaseChange.dbCoh_obj_of_adjunction_transformOver
#check @DCAG.Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf
#check @DCAG.Equivalence.ascent_dbCoh_quasiAffine
#check @DCAG.Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat
#check @DCAG.Equivalence.fFOrEquivOn_dbCoh_iff_forall_quasiAffine
#check @DCAG.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#check @DCAG.Duality.isFiniteType_of_isNoethSepFpHom
#check @DCAG.Reflexivity.braid_hom_braid_hom
#check @DCAG.Reflexivity.reflexMap_comp_map_reflexMap
#check @DCAG.Reflexivity.comp_reflexMap
#check @DCAG.Reflexivity.isZero_of_iso_biprod
#check @DCAG.Reflexivity.isIso_of_isSplitMono_of_iso
#check @DCAG.Reflexivity.isDerivedReflexive_of_nonempty_iso_bidual
#check @DCAG.Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull
#check @DCAG.BaseChange.exists_representative_isClosedImmersion
#check @DCAG.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt
#check @DCAG.Openness.derivedCategoryBMinus_totalRightDerived_modulePushforward
#check @DCAG.Openness.isPseudoCoherent_push_of_isProper
#check @DCAG.Duality.isPerfect_pull_push_of_isPerfect
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect
#check @DCAG.Duality.nonempty_rhoData_of_isNoethSepFpHom
#check @DCAG.Perfectness.fibreCohomologyVanishes_of_isPerfect_baseChange
#check @DCAG.Perfectness.exists_away_isPerfect_of_isPerfect_baseChange
#check @DCAG.Perfectness.isPerfect_sections_extension_of_isPerfect_pull
#check @DCAG.Perfectness.isPerfect_pull_of_isPerfect_sections_extension
#check @DCAG.Perfectness.exists_basicOpen_isPerfect
#check @DCAG.Perfectness.isPseudoCoherent_sections_and_isGE
#check @DCAG.Perfectness.mem_basicOpen_of_notMem_comap_primeIdealOf
#check @DCAG.Perfectness.isOpen_perfectLocus
#check @DCAG.Perfectness.isPerfect_pull_perfectLocusι
#check @DCAG.Perfectness.range_pointsMap_subset_perfectLocus
#check @DCAG.Perfectness.exists_lift_perfectLocusι
#check @DCAG.Perfectness.exists_isCompact_isOpen_subset_perfectLocus
#check @DCAG.Perfectness.exists_isQuasiCompactSpace_lift_isPerfect
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat
#check @DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat
#check @DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app
#check @DCAG.Duality.preservesCoproducts_upperTimes_of_isProper_of_isPerfect
#check @DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect
#check @DCAG.Duality.isIso_of_isIso_app_of_isCompactObject
#check @DCAG.Duality.isPerfect_of_comp_of_isSmooth
#check @DCAG.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian
#check @DCAG.Duality.reflectsIsomorphisms_pullQc
#check @DCAG.Duality.preservesCoproducts_of_comp_pullQc
#check @DCAG.Duality.pushQcPullQcIso
#check @DCAG.Duality.pushQcUpperTimesIso
#check @DCAG.Duality.isPerfect_of_isIso
#check @DCAG.Duality.preservesColimit_comp_of_preservesColimit
#check @DCAG.Duality.isTriangulated_tensorQcBi_flip_obj
#check @DCAG.Duality.preservesCoproducts_tensorQcBi_flip_obj
#check @DCAG.Duality.upperShriekQuasicoherent
#check @DCAG.Duality.sigmaLeft
#check @DCAG.Duality.baseChange_of_hasFiniteTorDimension
#check @DCAG.Duality.isIso_rho_app_of_hasFiniteTorDimension
#check @DCAG.Duality.isIso_pullQc_map_shriekBaseChange_app_of_hasFiniteTorDimension
#check @DCAG.Duality.isIso_pullQc_map_sigma_of_hasFiniteTorDimension
#check @DCAG.Duality.isIso_sigma_of_hasFiniteTorDimension
#check @DCAG.Perfectness.perfect_of_comp_of_surjective_of_flat
#check @DCAG.Perfectness.isPerfect_openSubspaceOfPoints_ι_comp
#check @DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension
#check @DCAG.BaseChange.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
#check @DCAG.BaseChange.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper
#check @DCAG.BaseChange.rightAdjointBaseChange_map_eq_mateEquiv_inv
#check @DCAG.BaseChange.theta_eq_squareBaseChange
#check @DCAG.BaseChange.upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#check @DCAG.BaseChange.isIso_upperTimesBeta_app_iff
#check @DCAG.BaseChange.isIso_upperTimesBeta_app_of_isProper
#check @DCAG.BaseChange.betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#check @DCAG.Invariance.isZero_homology_of_forall_hom_structureDerived_shift_eq_zero
#check @DCAG.BaseChange.exists_isGE_iff_forall_shift_hom_eq_zero
#check @DCAG.Invariance.isEquivalenceOn_tfae
#check @DCAG.Invariance.isRelPerfOver_of_isEquivalenceOn
#check @DCAG.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq
#check @DCAG.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq
#check @DCAG.Openness.isOpen_FMLocus_fmLocus_and_preimage_eq
#check @DCAG.Openness.isOpen_FMLocus_and_isOpen_fmLocus
#check @DCAG.Equivalence.descent_dbCoh_closedFibres
#check @DCAG.Equivalence.tfae_descentAscent
#check @DCAG.Equivalence.tfae_descentAscent_closedFibres
#check @DCAG.Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq
#check @DCAG.Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent
#check @DCAG.Openness.areFourierMukaiPartners_baseChange
#check @DCAG.Examples.representedGlobalSectionsRingEquiv
#check @DCAG.Examples.representedGlobalSectionsRingEquiv_compat
#check @DCAG.Examples.globalFunctionsIsField_of_isField
#check @DCAG.Examples.globalFunctionsIsField_of_isGenusOneCurve
#check @DCAG.Examples.representedBaseRingHom
#check @DCAG.Examples.representedCohomologyIsoCohomologyOverField
#check @DCAG.Examples.finrank_representedCohomology_eq
#check @DCAG.Examples.finrank_representedCohomology_one_unit_eq_genus
#check @DCAG.Examples.isZero_representedCohomology_of_topologicalKrullDim_le
#check @DCAG.Examples.Elliptic.structureObj_hom_shift_eq_zero_of_neg
#check @DCAG.Examples.Elliptic.hom_structureObj_shift_eq_zero_of_isGenusOneCurve
#check @DCAG.BaseChange.exists_adjunction_rightAdjointKernel
#check @DCAG.BaseChange.rightAdjointKernel_baseChange
#check @DCAG.BaseChange.dbCoh_obj_of_rightAdjointKernel
#check @DCAG.BaseChange.exists_adjunction_dbCoh_rightAdjointKernel
#check @DCAG.BaseChange.exists_adjunction_leftAdjointKernel
#check @DCAG.BaseChange.leftAdjointKernel_baseChange
#check @DCAG.Examples.Elliptic.isFiniteSumOf_unit_of_isField
#check @DCAG.Examples.Elliptic.isFiniteSumOf_unit_of_coh
#check @DCAG.Examples.unit_hom_ext_of_isTerminal
#check @DCAG.Examples.surjective_structureMapApp_of_surjective
#check @DCAG.Examples.surjective_terminalChartPullback_schemeSpaceMap
#check @DCAG.Examples.surjective_fSharp_app
#check @DCAG.Examples.Elliptic.exists_comp_unitStructureMap_eq_of_isGenusOneCurve
#check @DCAG.Examples.Elliptic.exists_end_structureObj_eq_pull_of_isGenusOneCurve
#check @DCAG.Examples.Elliptic.isoShiftSingleOfHomology
#check @DCAG.Examples.Elliptic.isTrivial_dualizingSheafOverField
#check @DCAG.Examples.Elliptic.isZero_homology_dualizingComplexOverField_of_ne
#check @DCAG.Examples.Elliptic.isZero_push_of_forall_hom_eq_zero
#check @DCAG.Examples.Elliptic.rightAdjointStructureSheafIso
#check @DCAG.Examples.Elliptic.hom_shift_structureObj_eq_zero_of_isGenusOneCurve
#check
    @DCAG.Examples.Elliptic.exists_generator_hom_structureObj_shift_one_of_isGenusOneCurve
#check @DCAG.Perfectness.perf_of_perf_pull_of_etale_surjective
#check @DCAG.Perfectness.isPseudoCoherent_of_pull_of_flat_surjective
#check @DCAG.RelativelyPerfect.isRelativelyPerfect_of_etaleLocallyRelativelyPerfect
#check @DCAG.BaseChange.isRelativelyPerfect_of_isQuasiPerfect
#check @DCAG.BaseChange.isRelPerfOverFst_of_closedFibres
#check @DCAG.BaseChange.isRelPerfOverSnd_of_closedFibres
#check @DCAG.BaseChange.isRelPerfOverFst_of_fibres
#check @DCAG.BaseChange.isRelPerfOverSnd_of_fibres
#check @DCAG.BaseChange.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae
#check @DCAG.BaseChange.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae
#check @DCAG.IntegralTransform.nonempty_transformOver_diagKernel_iso
#check @DCAG.IntegralTransform.nonempty_transformOver_comp_iso_convolution
#check @DCAG.BaseChange.baseChangeKernel_trivial_of_not_mem_image_supp
#check @DCAG.Perfectness.perf_of_fibreBoundedSome
#check @DCAG.Perfectness.perf_tfae
#check @DCAG.Perfectness.isPseudoCoherent_pull
#check @DCAG.Perfectness.perf_pull
#check @DCAG.AlgebraicSpace.qcHomIso
#check @DCAG.AlgebraicSpace.qcHomIsoSheafHomObj
#check @DCAG.AlgebraicSpace.qcHomIsoSheafHomObjOfIsPseudoCoherent
#check @DCAG.BaseChange.pullPushDataQc
#check @DCAG.RelativelyQuasiPerfect.tensorComparisonQc_naturality_left
#check @DCAG.Mates.torIndependent_of_isFlat_or_isFlat
#check @DCAG.RelativelyQuasiPerfect.isQuasiPerfect_qcHom_upperTimes
#check @DCAG.Duality.isPerfect_iff_hasFiniteTorDimension
#check @DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension
#check @DCAG.Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
#check @DCAG.BaseChange.isIso_relativeDualBaseChange
#check @DCAG.BaseChange.isIso_relativeDualBaseChange_of_isFlat
#check @DCAG.BaseChange.dbCoh_qcHom_upperTimes_structure
#check @DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_diagIdeal
#check @DCAG.Examples.Elliptic.isRelativelyPerfect_fst_snd_diagCone
#check @DCAG.Examples.Elliptic.nonempty_baseChangeKernel_diagCone_iso
#check @DCAG.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso
#check @DCAG.Examples.Elliptic.exists_isSphericalFibre_of_isEllipticFibration
#check @DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_idealSheaf
#check @DCAG.WeakApproximability.satisfiesWA_of_qcqs
#check @DCAG.WeakApproximability.isWeaklyApproximable_dqc_of_qcqs
-- [Lan26l] Lemma 3.1 (`lem:skyscraper`)
#check @DCAG.CompleteIntersection.homSkyscraperObjLinearEquiv
#check @DCAG.CompleteIntersection.finite_and_finrank_hom_skyscraperObj
-- [Lan26l] Lemma 5.2 (`lem:global_hoch`)
#check @DCAG.CompleteIntersection.isCoherent_hochschildSheaf
#check @DCAG.CompleteIntersection.derivedPushforwardHochschildSheafIso
#check @DCAG.CompleteIntersection.sectionsHochschildSheafEquiv
#check @DCAG.CompleteIntersection.sectionsHochschildSheafEquiv_restrict
#check @DCAG.CompleteIntersection.isLocalizedModule_localizedExt
#check @DCAG.CompleteIntersection.sectionsHochschildSheafEquiv_restrict_eq_localizedExt
#check @DCAG.CompleteIntersection.sheafExtGradedModule
#check @DCAG.CompleteIntersection.sheafExtGradedModule_smul_gen
-- [Lan26l] Proposition 5.3 (`prop:coherent_over_sym`)
#check @DCAG.CompleteIntersection.isFiniteType_sheafExtGradedModule
-- [Lan26l] Theorem 5.5 (`thm:global_growth`)
#check @DCAG.CompleteIntersection.hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk
-- [Lan26l] Proposition 1.3 (`prop:criterion`)
#check @DCAG.CompleteIntersection.isLocalCompleteIntersection_tfae
-- [Lan26l] Theorem 1.2 (`thm:lci`)
#check @DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_isEquivalence
-- [Lan26l] Corollary 1.4 (`cor:lci_visitor`)
#check @DCAG.CompleteIntersection.isLocalCompleteIntersection_of_fullyFaithful
-- [Lan26l] Corollary 1.5 (`cor:syntomic`)
#check @DCAG.CompleteIntersection.syntomic_iff_of_areFourierMukaiPartners
-- [Lan26l] Remark 6.1 (`rmk:general`)
#check @DCAG.CompleteIntersection.exists_linear_equivalence_fourierMukaiOn
#check @DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_areFourierMukaiPartners
#print axioms DCAG.AlgebraicSpace.Dqc_isTriangulated
#print axioms DCAG.AlgebraicSpace.dqcZ_compactlyGenerated
#print axioms DCAG.BaseChange.isIso_alpha_app_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc
#print axioms DCAG.BaseChange.flatBaseChangePulled
#print axioms DCAG.BaseChange.flatBaseChangeLeftQc_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_qcqs
#print axioms DCAG.BaseChange.isIso_alpha_app_id
#print axioms DCAG.BaseChange.isIso_beta_app_id
#print axioms DCAG.WeakApproximability.exists_hom_obj_shift_eq_zero_of_isCompactObject
#print axioms DCAG.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject
#print axioms DCAG.WeakApproximability.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ
#print axioms DCAG.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject_dqcZ
#print axioms DCAG.WeakApproximability.push_of_isOpenImmersion
#print axioms DCAG.WeakApproximability.push_of_isOpenImmersion_supported
#print axioms DCAG.WeakApproximability.standardMinusC_iff_isPseudoCoherent
#print axioms DCAG.WeakApproximability.standardMinusC_iff_of_isNoetherian
#print axioms DCAG.WeakApproximability.standardBoundedC_iff_of_isNoetherian
#print axioms DCAG.WeakApproximability.exists_standardMinusC_iff_derivedCategoryBMinus_coh
#print axioms
    DCAG.WeakApproximability.exists_standardBoundedC_iff_derivedCategoryBBounded_coh
#print axioms DCAG.WeakApproximability.satisfiesWA_of_isElementaryDistinguishedSquare
#print axioms DCAG.WeakApproximability.exists_recollement_dqcZ_of_isOpenImmersion
#print axioms DCAG.WeakApproximability.isIso_edsAdj_unit_counit_and_tExact
#print axioms DCAG.WeakApproximability.isBounded_pullZ_iff_and_isBounded_pushZ_edsEtaleMap
#print axioms DCAG.WeakApproximability.exists_bigFppfSite_isAffine_nonempty_terminalObj
#print axioms
    DCAG.WeakApproximability.satisfiesStandardWA_of_isElementaryDistinguishedSquare
#print axioms DCAG.WeakApproximability.satisfiesStandardWA_of_qcqs
#print axioms DCAG.WeakApproximability.locallySmall_D
#print axioms DCAG.WeakApproximability.locallySmall_dqcZ
#print axioms DCAG.WeakApproximability.locallySmall_qcohDerived
#print axioms DCAG.WeakApproximability.exists_hom_shift_eq_zero_of_recollement_dqcZ
#print axioms DCAG.WeakApproximability.isCoherent_dqcZ_of_isNoetherianSpace
#print axioms DCAG.WeakApproximability.isCoherent_dqcZ_of_isNoetherianSpace_nonVacuity
#print axioms DCAG.WeakApproximability.exists_isCoherent_dqcZ_int
#print axioms DCAG.WeakApproximability.inPreferredClass_standardTStructure
#print axioms DCAG.WeakApproximability.inPreferredClass_standardTStructure_of_qcqs
#print axioms DCAG.WeakApproximability.minusC_boundedC_eq_standard
#print axioms DCAG.WeakApproximability.minusC_boundedC_eq_standard_of_qcqs
#print axioms DCAG.AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective
#print axioms DCAG.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective
#print axioms
  DCAG.AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
#print axioms DCAG.AlgebraicSpace.tfae_isZero_pull
#print axioms DCAG.AlgebraicSpace.isQuasiAffineHom_of_comp_of_diagonal
#print axioms DCAG.AlgebraicSpace.isZero_of_isZero_push_of_factorization
#print axioms DCAG.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom
#print axioms DCAG.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom
#print axioms DCAG.AlgebraicSpace.tensorQcRightQcHomAdj
#print axioms DCAG.AlgebraicSpace.tensorQcRightAdjointIsoQcHom
#print axioms DCAG.AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent
#print axioms DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_coheratorAdj_of_perf
#print axioms DCAG.RelativelyQuasiPerfect.pushQcQcHomUpperTimesIso
#print axioms DCAG.RelativelyQuasiPerfect.pushQcQcHomUpperTimesIsoApp
#print axioms DCAG.RelativelyQuasiPerfect.isQuasiPerfect_tensorObj_of_perf
#print axioms DCAG.RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE
#print axioms DCAG.RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_structureQcObj
#print axioms DCAG.AlgebraicSpace.isCoherentOnSite_homology_smallEtaleDerivedSheafHom
#print axioms DCAG.AlgebraicSpace.isPseudoCoherent_smallEtaleDerivedSheafHom
#print axioms
    DCAG.RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj
#print axioms DCAG.RelativelyQuasiPerfect.dbCoh_sheafHomObj_upperTimes_structureQcObj
#print axioms DCAG.RelativelyQuasiPerfect.isZero_iff_isZero_push_tensorObj
#print axioms DCAG.RelativelyQuasiPerfect.exists_isGE_upperShriek_obj
#print axioms DCAG.RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj
#print axioms DCAG.BaseChange.isRelativelyPerfect_of_transformOver_preserves_dbCoh
#print axioms DCAG.RelativelyQuasiPerfect.upperTimes_id_structureSheaf_coh
#print axioms DCAG.BaseChange.isQuasiPerfect_of_isRelativelyPerfect
#print axioms DCAG.BaseChange.exists_isGE_iff_hom_shift_eq_zero
#print axioms DCAG.BaseChange.exists_isLE_iff_hom_shift_neg_eq_zero
#print axioms DCAG.BaseChange.isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect
#print axioms DCAG.BaseChange.isTorIndependentSquare_cube_faces_of_isFlatHom
#print axioms DCAG.BaseChange.dbCohSupported_push_of_isProper
#print axioms DCAG.BaseChange.isRelPerfOver_and_isZero_fibreTransform_of_notMem
#print axioms DCAG.BaseChange.transformOver_preserves_dbCoh_of_isRelativelyPerfect
#print axioms DCAG.AlgebraicSpace.pull_mem_dqc_supportedOn_preimage
#print axioms DCAG.AlgebraicSpace.push_mem_dqc_supportedOn
#print axioms
    DCAG.AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom
#print axioms DCAG.PreferredEquivalence.pec_of_isElementaryDistinguishedSquare
#print axioms DCAG.PreferredEquivalence.pec_of_qcqs
#print axioms DCAG.RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj
#print axioms DCAG.RelativelyQuasiPerfect.exists_isCompactGeneratorQc
#print axioms DCAG.AlgebraicSpace.isIso_sheafHomPullbackMap_of_hasFiniteTorDimension
#print axioms DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_of_isPseudoCoherent
#print axioms DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent
#print axioms DCAG.Perfectness.dbqc_push_representative
#print axioms DCAG.Perfectness.dbqc_push_representative_structureDerived
#print axioms DCAG.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push
#print axioms DCAG.Perfectness.hasFiniteFlatDimension_of_perf
#print axioms DCAG.Perfectness.tensorPointBounded_of_hasFiniteFlatDimension
#print axioms DCAG.Perfectness.fibreBounded_of_tensorPointBounded
#print axioms DCAG.Perfectness.homBounded_of_perf
#print axioms DCAG.Perfectness.homPointBounded_of_homBounded
#print axioms DCAG.Perfectness.isPerfect_iff_fibreUniformlyBoundedBelow
#print axioms DCAG.Perfectness.homBounded_of_fibreUniformlyBoundedBelow
#print axioms
    DCAG.Perfectness.isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint
#print axioms DCAG.Perfectness.perf_of_fibreBounded
#print axioms DCAG.Perfectness.perf_iff_fibreBounded
#print axioms DCAG.Perfectness.perf_of_tensorPointBounded
#print axioms DCAG.Perfectness.homBounded_of_fibreBounded
#print axioms DCAG.Perfectness.perf_of_homPointBounded
#print axioms DCAG.Perfectness.perf_of_homBounded
#print axioms DCAG.Perfectness.perf_iff_exists_isEtalePresentation_perf_pull
#print axioms DCAG.Perfectness.perf_iff_forall_isEtalePresentation_perf_pull
#print axioms DCAG.Perfectness.isPseudoCoherent_iff_isPseudoCoherent_pull
#print axioms DCAG.Perfectness.exists_dbCoh_pull_iff_forall_dbCoh_pull
#print axioms DCAG.Perfectness.perf_of_perf_pull_of_flat_surjective
#print axioms DCAG.RelativelyPerfect.dbqc_of_isRelativelyPerfect
#print axioms DCAG.RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated
#print axioms DCAG.RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom
#print axioms DCAG.RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom
#print axioms DCAG.RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback
#print axioms DCAG.RelativelyPerfect.isRelativelyPerfect_of_flatLocally
#print axioms DCAG.RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally
#print axioms
    DCAG.RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated
#print axioms DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_iff_isRelativelyPerfect
#print axioms DCAG.RelativelyPerfect.relativePerfectness_tfae
#print axioms DCAG.Duality.chi
#print axioms DCAG.Duality.chi_naturality
#print axioms DCAG.Duality.isIso_chi_of_perf
#print axioms DCAG.Duality.isIso_chi_of_perf_of_isNoethSepFpHom
#print axioms DCAG.Duality.sigma
#print axioms DCAG.Duality.sigma_naturality
#print axioms DCAG.Duality.isIso_sigma_of_perf
#print axioms DCAG.Duality.isIso_chi_and_isIso_sigma_of_perf
#print axioms DCAG.Duality.upperTimesBaseChange
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isAffine
#print axioms DCAG.Mates.isIso_theta_of_torIndep
#print axioms DCAG.Mates.isIso_theta_of_isEtale
#print axioms DCAG.Mates.isIso_theta_of_isFlat
#print axioms DCAG.Mates.isIso_theta_iff_isIso_upperTimesXi
#print axioms DCAG.Mates.isIso_upperTimesXi_of_torIndep
#print axioms DCAG.Mates.isPullback_and_torIndep_vert_comp
#print axioms DCAG.Mates.beta_vert_comp_qc
#print axioms DCAG.Mates.isPullback_and_torIndep_and_beta_vert_comp
#print axioms DCAG.Mates.nonempty_sp
#print axioms DCAG.Mates.isIso_theta_of_isEtale_id
#print axioms DCAG.Mates.torIndep_and_isIso_theta_and_isIso_upperTimesXi_id
#print axioms DCAG.Mates.isPullback_and_torIndep_vert_comp_id
#print axioms DCAG.RelativelyQuasiPerfect.isQuasiPerfect_sheafHomObj_upperTimes_of_perf
#print axioms
    DCAG.RelativelyQuasiPerfect.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom
#print axioms DCAG.AlgebraicSpace.mem_supportOfSheaf_iff_mem_support_sections
#print axioms DCAG.AlgebraicSpace.sectionsHomologyIso
#print axioms DCAG.AlgebraicSpace.isZero_pull_chartRepresentative_iff
#print axioms DCAG.AlgebraicSpace.fgHomology_chartSections
#print axioms DCAG.AlgebraicSpace.supp_eq_derivedFibreSupport
#print axioms DCAG.AlgebraicSpace.isZero_pull_iff_of_point_eq
#print axioms DCAG.AlgebraicSpace.derivedFibreSupport_eq
#print axioms DCAG.Perfectness.isPerfect_localization_of_fibre
#print axioms DCAG.Perfectness.isBounded_fibre_of_isPerfect_localization
#print axioms DCAG.Perfectness.isZero_homology_pull_chartRepresentative_iff
#print axioms DCAG.Perfectness.exists_chart_generalization
#print axioms DCAG.AlgebraicSpace.exists_isClosedPt_mem_closure
#print axioms DCAG.Perfectness.exists_dbCoh_pull_iff_forall_generalization
#print axioms DCAG.Perfectness.perf_of_fibreBoundedSomeClosed
#print axioms DCAG.Perfectness.perf_of_fibreBoundedClosed
#print axioms DCAG.Mates.pullMonoidal
#print axioms DCAG.Mates.pullQcMonoidal
#print axioms DCAG.BaseChange.pullQcMonoidal_δ_hom
#print axioms DCAG.Mates.dqcRestriction_pull_isTriangulated
#print axioms DCAG.Mates.dqcRestriction_push_isTriangulated
#print axioms DCAG.Mates.dqcRestriction_adj_commShift
#print axioms DCAG.Mates.dqcRestriction_pullComp_hom_commShift
#print axioms DCAG.Mates.dqcRestriction_pullId_hom_commShift
#print axioms DCAG.Mates.dqc_pushComp_hom_commShift
#print axioms DCAG.Mates.dqc_pushId_hom_commShift
#print axioms DCAG.BaseChange.mateEquiv_alphaQc_eq_betaQc
#print axioms DCAG.BaseChange.counitSquare_alphaQc_betaQc
#print axioms DCAG.BaseChange.unitSquare_alphaQc_betaQc
#print axioms DCAG.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
#print axioms DCAG.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_id
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isIso
#print axioms DCAG.Duality.upperShriekIsoOfHom
#print axioms DCAG.Duality.exists_dominating_compactification
#print axioms DCAG.Duality.nonempty_upperShriek_iso
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale
#print axioms DCAG.Duality.rho
#print axioms DCAG.Duality.isIso_rho_app_of_dplusQc
#print axioms DCAG.Duality.shriekBaseChange
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isEtale
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isOpenImmersion
#print axioms DCAG.Duality.exists_kill
#print axioms DCAG.Duality.exists_kill_open
#print axioms DCAG.Duality.exists_annihilator
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isClosed
#print axioms DCAG.Duality.isIso_rho_app_of_isProper
#print axioms DCAG.Mates.torIndependent_of_isZero_homology
#print axioms DCAG.Mates.pushStructureIso
#print axioms DCAG.Mates.isZero_homology_of_iso
#print axioms DCAG.Mates.torIndependent_of_thetaIsoAtStructure
#print axioms DCAG.Perfectness.isBounded_of_perf
#print axioms DCAG.Perfectness.perf_iff_dbqc_of_representative
#print axioms DCAG.Perfectness.isOpen_setOf_exists_represents_perf_pull
#print axioms DCAG.Perfectness.perfectLocus_eq_forall
#print axioms DCAG.Duality.hom_eq_zero_of_supported
#print axioms DCAG.Duality.isZero_upperTimes_of_range_subset
#print axioms DCAG.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#print axioms DCAG.Duality.isIso_rho_app_of_isProper_comp
#print axioms DCAG.Mates.nonempty_chartData
#print axioms DCAG.Mates.essentialDensity
#print axioms DCAG.Mates.torIndep_of_isIso_theta
#print axioms DCAG.BaseChange.isClosedImmersion_residueRep
#print axioms DCAG.BaseChange.isPseudoCoherent_push_unit
#print axioms DCAG.BaseChange.perf_iff_forall_dbCoh_tensorObj_push_residueRep
#print axioms DCAG.Mates.exactPairingDqc
#print axioms DCAG.Mates.pullQcBraided
#print axioms DCAG.RelativelyQuasiPerfect.isIso_tensorComparisonQc_of_perf
#print axioms
    DCAG.RelativelyQuasiPerfect.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom
#print axioms DCAG.RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect
#print axioms DCAG.Duality.pullQcIdIso
#print axioms DCAG.Duality.selfFibreFstIso
#print axioms DCAG.Duality.selfFibreSndIso
#print axioms DCAG.Duality.nonempty_compactification
#print axioms DCAG.Duality.qcqs_compactification_space
#print axioms DCAG.Duality.nonempty_rhoData
#print axioms DCAG.AlgebraicSpace.dplusCoh_pull_of_isFlat
#print axioms DCAG.AlgebraicSpace.derivedCategoryBBounded_coh_pull_of_isFlat
#print axioms DCAG.AlgebraicSpace.dplusCoh_of_pull_chart
#print axioms DCAG.AlgebraicSpace.derivedCategoryBBounded_coh_of_pull_chart
#print axioms DCAG.BaseChange.isRelPerfOver_of_faithfullyFlat_baseChangeKernel
#print axioms DCAG.BaseChange.fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom
#print axioms DCAG.BaseChange.isRelPerfOverFst_baseChangeKernel_quasiAffine_and_fibres
#print axioms DCAG.BaseChange.isRelPerfOverSnd_baseChangeKernel_quasiAffine_and_fibres
#print axioms DCAG.BaseChange.isRelPerfOverFst_iff_exists_faithfullyFlat_baseChangeKernel
#print axioms DCAG.BaseChange.isRelPerfOverSnd_iff_exists_faithfullyFlat_baseChangeKernel
#print axioms DCAG.BaseChange.transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect
#print axioms DCAG.BaseChange.exists_representative_isPseudoCoherent_push_structureDerived
#print axioms DCAG.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh
#print axioms DCAG.BaseChange.isRelativelyPerfect_tfae
#print axioms DCAG.BaseChange.isRelPerfOver_baseChangeKernel_tfae
#print axioms DCAG.BaseChange.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace
#print axioms DCAG.BaseChange.isRelativelyPerfect_iff_transformOver_preserves
#print axioms DCAG.BaseChange.isRelativelyPerfect_iff_transformOver_preserves_dbCoh
#print axioms DCAG.Openness.isOpen_relPerfLocusFst
#print axioms DCAG.Openness.isOpen_relPerfLocusSnd
#print axioms DCAG.RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor
#print axioms DCAG.Equivalence.isIso_mateEquiv_symm_alphaQc
#print axioms DCAG.Duality.derivedCategoryBPlus_twistedInverseImage_of_isProper
#print axioms DCAG.WeakApproximability.isZero_representedZariskiPullback_iff
#print axioms DCAG.Duality.coh_iff_isCoherent
#print axioms DCAG.Duality.coh_representedZariskiPullback_iff
#print axioms DCAG.Duality.coh_of_iso
#print axioms DCAG.Reflexivity.dplusCoh_of_iso
#print axioms DCAG.Duality.dplusCoh_representedDuality_iff
#print axioms DCAG.Duality.dplusCoh_representedRightAdjoint
#print axioms DCAG.Duality.exists_isOpenImmersion_isProper_of_isAffine
#print axioms DCAG.Duality.exists_siteCompactification_of_isAffine
#print axioms DCAG.Duality.exists_compactification_dplusCoh_upperShriek
#print axioms DCAG.Duality.dplusQc_upperShriek
#print axioms DCAG.Duality.exists_affine_surjective_chart
#print axioms DCAG.Duality.exists_noetherian_chart
#print axioms DCAG.Duality.nonempty_compactification_p_comp_j
#print axioms DCAG.Duality.exists_compactification_dplusCoh_upperShriek_upperShriek
#print axioms DCAG.Duality.dplusCoh_upperShriek_obj_of_isAffine
#print axioms DCAG.Duality.dplusCoh_upperShriek_obj
#print axioms DCAG.Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek
#print axioms DCAG.BaseChange.dbCoh_obj_of_adjunction_transformOver
#print axioms DCAG.Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf
#print axioms DCAG.Equivalence.ascent_dbCoh_quasiAffine
#print axioms DCAG.Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat
#print axioms DCAG.Equivalence.fFOrEquivOn_dbCoh_iff_forall_quasiAffine
#print axioms DCAG.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#print axioms DCAG.Duality.isFiniteType_of_isNoethSepFpHom
#print axioms DCAG.Reflexivity.braid_hom_braid_hom
#print axioms DCAG.Reflexivity.reflexMap_comp_map_reflexMap
#print axioms DCAG.Reflexivity.comp_reflexMap
#print axioms DCAG.Reflexivity.isZero_of_iso_biprod
#print axioms DCAG.Reflexivity.isIso_of_isSplitMono_of_iso
#print axioms DCAG.Reflexivity.isDerivedReflexive_of_nonempty_iso_bidual
#print axioms DCAG.Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull
#print axioms DCAG.BaseChange.exists_representative_isClosedImmersion
#print axioms DCAG.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt
#print axioms DCAG.Openness.derivedCategoryBMinus_totalRightDerived_modulePushforward
#print axioms DCAG.Openness.isPseudoCoherent_push_of_isProper
#print axioms DCAG.Duality.isPerfect_pull_push_of_isPerfect
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect
#print axioms DCAG.Duality.nonempty_rhoData_of_isNoethSepFpHom
#print axioms DCAG.Perfectness.fibreCohomologyVanishes_of_isPerfect_baseChange
#print axioms DCAG.Perfectness.exists_away_isPerfect_of_isPerfect_baseChange
#print axioms DCAG.Perfectness.isPerfect_sections_extension_of_isPerfect_pull
#print axioms DCAG.Perfectness.isPerfect_pull_of_isPerfect_sections_extension
#print axioms DCAG.Perfectness.exists_basicOpen_isPerfect
#print axioms DCAG.Perfectness.isPseudoCoherent_sections_and_isGE
#print axioms DCAG.Perfectness.mem_basicOpen_of_notMem_comap_primeIdealOf
#print axioms DCAG.Perfectness.isOpen_perfectLocus
#print axioms DCAG.Perfectness.isPerfect_pull_perfectLocusι
#print axioms DCAG.Perfectness.range_pointsMap_subset_perfectLocus
#print axioms DCAG.Perfectness.exists_lift_perfectLocusι
#print axioms DCAG.Perfectness.exists_isCompact_isOpen_subset_perfectLocus
#print axioms DCAG.Perfectness.exists_isQuasiCompactSpace_lift_isPerfect
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat
#print axioms DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app
#print axioms DCAG.Duality.preservesCoproducts_upperTimes_of_isProper_of_isPerfect
#print axioms DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect
#print axioms DCAG.Duality.isIso_of_isIso_app_of_isCompactObject
#print axioms DCAG.Duality.isPerfect_of_comp_of_isSmooth
#print axioms DCAG.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian
#print axioms DCAG.Duality.reflectsIsomorphisms_pullQc
#print axioms DCAG.Duality.preservesCoproducts_of_comp_pullQc
#print axioms DCAG.Duality.pushQcPullQcIso
#print axioms DCAG.Duality.pushQcUpperTimesIso
#print axioms DCAG.Duality.isPerfect_of_isIso
#print axioms DCAG.Duality.preservesColimit_comp_of_preservesColimit
#print axioms DCAG.Duality.isTriangulated_tensorQcBi_flip_obj
#print axioms DCAG.Duality.preservesCoproducts_tensorQcBi_flip_obj
#print axioms DCAG.Duality.upperShriekQuasicoherent
#print axioms DCAG.Duality.sigmaLeft
#print axioms DCAG.Duality.baseChange_of_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_rho_app_of_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_pullQc_map_shriekBaseChange_app_of_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_pullQc_map_sigma_of_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_sigma_of_hasFiniteTorDimension
#print axioms DCAG.Perfectness.perfect_of_comp_of_surjective_of_flat
#print axioms DCAG.Perfectness.isPerfect_openSubspaceOfPoints_ι_comp
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat_of_hasFiniteTorDimension
#print axioms DCAG.BaseChange.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
#print axioms
    DCAG.BaseChange.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper
#print axioms DCAG.BaseChange.rightAdjointBaseChange_map_eq_mateEquiv_inv
#print axioms DCAG.BaseChange.theta_eq_squareBaseChange
#print axioms
    DCAG.BaseChange.upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#print axioms DCAG.BaseChange.isIso_upperTimesBeta_app_iff
#print axioms DCAG.BaseChange.isIso_upperTimesBeta_app_of_isProper
#print axioms DCAG.BaseChange.betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#print axioms DCAG.Invariance.isZero_homology_of_forall_hom_structureDerived_shift_eq_zero
#print axioms DCAG.BaseChange.exists_isGE_iff_forall_shift_hom_eq_zero
#print axioms DCAG.Invariance.isEquivalenceOn_tfae
#print axioms DCAG.Invariance.isRelPerfOver_of_isEquivalenceOn
#print axioms DCAG.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq
#print axioms DCAG.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq
#print axioms DCAG.Openness.isOpen_FMLocus_fmLocus_and_preimage_eq
#print axioms DCAG.Openness.isOpen_FMLocus_and_isOpen_fmLocus
#print axioms DCAG.Equivalence.descent_dbCoh_closedFibres
#print axioms DCAG.Equivalence.tfae_descentAscent
#print axioms DCAG.Equivalence.tfae_descentAscent_closedFibres
#print axioms DCAG.Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq
#print axioms DCAG.Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent
#print axioms DCAG.Openness.areFourierMukaiPartners_baseChange
#print axioms DCAG.Examples.representedGlobalSectionsRingEquiv
#print axioms DCAG.Examples.representedGlobalSectionsRingEquiv_compat
#print axioms DCAG.Examples.globalFunctionsIsField_of_isField
#print axioms DCAG.Examples.globalFunctionsIsField_of_isGenusOneCurve
#print axioms DCAG.Examples.representedBaseRingHom
#print axioms DCAG.Examples.representedCohomologyIsoCohomologyOverField
#print axioms DCAG.Examples.finrank_representedCohomology_eq
#print axioms DCAG.Examples.finrank_representedCohomology_one_unit_eq_genus
#print axioms DCAG.Examples.isZero_representedCohomology_of_topologicalKrullDim_le
#print axioms DCAG.Examples.Elliptic.structureObj_hom_shift_eq_zero_of_neg
#print axioms DCAG.Examples.Elliptic.hom_structureObj_shift_eq_zero_of_isGenusOneCurve
#print axioms DCAG.BaseChange.exists_adjunction_rightAdjointKernel
#print axioms DCAG.BaseChange.rightAdjointKernel_baseChange
#print axioms DCAG.BaseChange.dbCoh_obj_of_rightAdjointKernel
#print axioms DCAG.BaseChange.exists_adjunction_dbCoh_rightAdjointKernel
#print axioms DCAG.BaseChange.exists_adjunction_leftAdjointKernel
#print axioms DCAG.BaseChange.leftAdjointKernel_baseChange
#print axioms DCAG.Examples.Elliptic.isFiniteSumOf_unit_of_isField
#print axioms DCAG.Examples.Elliptic.isFiniteSumOf_unit_of_coh
#print axioms DCAG.Examples.unit_hom_ext_of_isTerminal
#print axioms DCAG.Examples.surjective_structureMapApp_of_surjective
#print axioms DCAG.Examples.surjective_terminalChartPullback_schemeSpaceMap
#print axioms DCAG.Examples.surjective_fSharp_app
#print axioms DCAG.Examples.Elliptic.exists_comp_unitStructureMap_eq_of_isGenusOneCurve
#print axioms DCAG.Examples.Elliptic.exists_end_structureObj_eq_pull_of_isGenusOneCurve
#print axioms DCAG.Examples.Elliptic.isoShiftSingleOfHomology
#print axioms DCAG.Examples.Elliptic.isTrivial_dualizingSheafOverField
#print axioms DCAG.Examples.Elliptic.isZero_homology_dualizingComplexOverField_of_ne
#print axioms DCAG.Examples.Elliptic.isZero_push_of_forall_hom_eq_zero
#print axioms DCAG.Examples.Elliptic.rightAdjointStructureSheafIso
#print axioms DCAG.Examples.Elliptic.hom_shift_structureObj_eq_zero_of_isGenusOneCurve
#print axioms
    DCAG.Examples.Elliptic.exists_generator_hom_structureObj_shift_one_of_isGenusOneCurve
#print axioms DCAG.Perfectness.perf_of_perf_pull_of_etale_surjective
#print axioms DCAG.Perfectness.isPseudoCoherent_of_pull_of_flat_surjective
#print axioms DCAG.RelativelyPerfect.isRelativelyPerfect_of_etaleLocallyRelativelyPerfect
#print axioms DCAG.BaseChange.isRelativelyPerfect_of_isQuasiPerfect
#print axioms DCAG.BaseChange.isRelPerfOverFst_of_closedFibres
#print axioms DCAG.BaseChange.isRelPerfOverSnd_of_closedFibres
#print axioms DCAG.BaseChange.isRelPerfOverFst_of_fibres
#print axioms DCAG.BaseChange.isRelPerfOverSnd_of_fibres
#print axioms DCAG.BaseChange.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae
#print axioms DCAG.BaseChange.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae
#print axioms DCAG.IntegralTransform.nonempty_transformOver_diagKernel_iso
#print axioms DCAG.IntegralTransform.nonempty_transformOver_comp_iso_convolution
#print axioms DCAG.BaseChange.baseChangeKernel_trivial_of_not_mem_image_supp
#print axioms DCAG.Perfectness.perf_of_fibreBoundedSome
#print axioms DCAG.Perfectness.perf_tfae
#print axioms DCAG.Perfectness.isPseudoCoherent_pull
#print axioms DCAG.Perfectness.perf_pull
#print axioms DCAG.AlgebraicSpace.qcHomIso
#print axioms DCAG.AlgebraicSpace.qcHomIsoSheafHomObj
#print axioms DCAG.AlgebraicSpace.qcHomIsoSheafHomObjOfIsPseudoCoherent
#print axioms DCAG.BaseChange.pullPushDataQc
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparisonQc_naturality_left
#print axioms DCAG.Mates.torIndependent_of_isFlat_or_isFlat
#print axioms DCAG.RelativelyQuasiPerfect.isQuasiPerfect_qcHom_upperTimes
#print axioms DCAG.Duality.isPerfect_iff_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension
#print axioms DCAG.Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
#print axioms DCAG.BaseChange.isIso_relativeDualBaseChange
#print axioms DCAG.BaseChange.isIso_relativeDualBaseChange_of_isFlat
#print axioms DCAG.BaseChange.dbCoh_qcHom_upperTimes_structure
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_diagIdeal
#print axioms DCAG.Examples.Elliptic.isRelativelyPerfect_fst_snd_diagCone
#print axioms DCAG.Examples.Elliptic.nonempty_baseChangeKernel_diagCone_iso
#print axioms DCAG.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso
#print axioms DCAG.Examples.Elliptic.exists_isSphericalFibre_of_isEllipticFibration
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_idealSheaf
#print axioms DCAG.WeakApproximability.satisfiesWA_of_qcqs
#print axioms DCAG.WeakApproximability.isWeaklyApproximable_dqc_of_qcqs
-- [Lan26l] Lemma 3.1 (`lem:skyscraper`)
#print axioms DCAG.CompleteIntersection.homSkyscraperObjLinearEquiv
#print axioms DCAG.CompleteIntersection.finite_and_finrank_hom_skyscraperObj
-- [Lan26l] Lemma 5.2 (`lem:global_hoch`)
#print axioms DCAG.CompleteIntersection.isCoherent_hochschildSheaf
#print axioms DCAG.CompleteIntersection.derivedPushforwardHochschildSheafIso
#print axioms DCAG.CompleteIntersection.sectionsHochschildSheafEquiv
#print axioms DCAG.CompleteIntersection.sectionsHochschildSheafEquiv_restrict
#print axioms DCAG.CompleteIntersection.isLocalizedModule_localizedExt
#print axioms
    DCAG.CompleteIntersection.sectionsHochschildSheafEquiv_restrict_eq_localizedExt
#print axioms DCAG.CompleteIntersection.sheafExtGradedModule
#print axioms DCAG.CompleteIntersection.sheafExtGradedModule_smul_gen
-- [Lan26l] Proposition 5.3 (`prop:coherent_over_sym`)
#print axioms DCAG.CompleteIntersection.isFiniteType_sheafExtGradedModule
-- [Lan26l] Theorem 5.5 (`thm:global_growth`)
#print axioms
    DCAG.CompleteIntersection.hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk
-- [Lan26l] Proposition 1.3 (`prop:criterion`)
#print axioms DCAG.CompleteIntersection.isLocalCompleteIntersection_tfae
-- [Lan26l] Theorem 1.2 (`thm:lci`)
#print axioms DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_isEquivalence
-- [Lan26l] Corollary 1.4 (`cor:lci_visitor`)
#print axioms DCAG.CompleteIntersection.isLocalCompleteIntersection_of_fullyFaithful
-- [Lan26l] Corollary 1.5 (`cor:syntomic`)
#print axioms DCAG.CompleteIntersection.syntomic_iff_of_areFourierMukaiPartners
-- [Lan26l] Remark 6.1 (`rmk:general`)
#print axioms DCAG.CompleteIntersection.exists_linear_equivalence_fourierMukaiOn
#print axioms
    DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_areFourierMukaiPartners
-- [Bal09] Theorem 7.13, for projective schemes
#check @DCAG.CompleteIntersection.areFourierMukaiPartners_of_isEquivalence
#print axioms DCAG.CompleteIntersection.areFourierMukaiPartners_of_isEquivalence
-- [Lan26k] Corollary 1.3 (`cor:intro_projective`)
#check
    @DCAG.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective
#check @DCAG.Invariance.topologicalKrullDim_eq_of_isProjective
#print axioms
    DCAG.Invariance.dimension_eq_and_connectedComponents_and_isCohenMacaulay_iff_of_isProjective
#print axioms DCAG.Invariance.topologicalKrullDim_eq_of_isProjective
#check @AlgebraicGeometry.Scheme.HasPseudoRationalSingularities
#check @AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived
#check @AlgebraicGeometry.Scheme.Modules.exists_iso_biprod_of_derivedSupp_eq_union
#check @AlgebraicGeometry.Scheme.Modules.exists_iso_skyscraperObj_shift
#check @AlgebraicGeometry.Scheme.Modules.isConnected_derivedSupp
#check @AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso
#check @AlgebraicGeometry.Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq
#check @AlgebraicGeometry.Scheme.eq_univ_of_mem_irreducibleComponents
#check @AlgebraicGeometry.Scheme.exists_genericSection_mem_canonicalForms_iff
#check @AlgebraicGeometry.Scheme.exists_range_algebraMap_stalk_eq
#check @AlgebraicGeometry.Scheme.finrank_kaehlerDifferential_functionField
#check @AlgebraicGeometry.Scheme.free_exteriorPower_and_injective_of_isRegularLocalRing_stalk
#check @AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_exists_formGerm_eq
#check @AlgebraicGeometry.Scheme.pushforwardCanonicalForms_eq_iff
#check @AlgebraicGeometry.Scheme.pushforwardCanonicalForms_le
#check @AlgebraicGeometry.Scheme.trdeg_functionField_eq
#check @AlgebraicGeometry.isVariety_of_smooth_of_grpObj
#check @DCAG.CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff
#check @DCAG.FieldKernels.IsInducedStalkEquiv
#check @DCAG.FieldKernels.IsPartnerKernel
#check @DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_leftKernel
#check @DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_rightKernel
#check @DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_fst
#check @DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_snd
#check @DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingSheaf
#check @DCAG.FieldKernels.IsPartnerKernel.derivedSupp_fourierMukai_skyscraperObj
#check @DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel
#check @DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel_fourierMukai_skyscraperObj
#check @DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus
#check @DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_fst_eq
#check @DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_snd_eq
#check @DCAG.FieldKernels.IsPartnerKernel.invertibleCurveDegree_dualizingSheaf_eq_zero
#check @DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusion
#check @DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusionSnd
#check @DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn_translationTransform
#check @DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_iff_of_mem_derivedSupp
#check @DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_stalk_of_mem_fibre
#check @DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver
#check @DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_leftKernel
#check @DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_rightKernel
#check @DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_iff
#check @DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_of_forall_degree_ne_zero
#check @DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd_iff
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_leftKernel
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_rightKernel
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_convolution_rightKernel_iso_diagonal
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_dualizingSheaf_shift
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_of_iso_on_boundedCoherentDerived
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_leftKernel_iso_rightKernel
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_leftKernel_boundedCoherentDerived
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_relativeDual_rightKernel_iso
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_rightKernel_convolution_iso_diagonal
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingComplex_iso
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingSheaf_iso
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_mul_iso
#check @DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_one_iso
#check @DCAG.FieldKernels.IsPartnerKernel.pointLocusFst
#check @DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd
#check @DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_derivedSupp
#check @DCAG.FieldKernels.IsPartnerKernel.swapKernel_leftKernel
#check @DCAG.FieldKernels.IsPartnerKernel.swapKernel_rightKernel
#check @DCAG.FieldKernels.bijective_residue_comp_stalkMap_fst
#check @DCAG.FieldKernels.bijective_residue_comp_stalkMap_snd
#check @DCAG.FieldKernels.bijective_tensorStalkProduct_dualizingSheaf
#check @DCAG.FieldKernels.convolutionAssoc
#check @DCAG.FieldKernels.convolutionDiagonal
#check @DCAG.FieldKernels.diagonalConvolution
#check @DCAG.FieldKernels.dualizingSheafIsoCanonicalForms
#check @DCAG.FieldKernels.existsUnique_addEquiv_stalk_dualizingSheaf
#check @DCAG.FieldKernels.exists_dualizingSheaf_hom_genericSheaf
#check @DCAG.FieldKernels.exists_isInvertible_derivedPullback_dualizingSheaf_iso
#check @DCAG.FieldKernels.exists_isInvertible_dualizingSheaf_iso_of_isGorenstein
#check @DCAG.FieldKernels.exists_isPartnerKernel_isNormal_not_isNormal
#check @DCAG.FieldKernels.exists_isPartnerKernel_not_hasPseudoRationalSingularities
#check @DCAG.FieldKernels.exists_isToricVariety
#check @DCAG.FieldKernels.exists_isToricVariety_fieldExtension
#check @DCAG.FieldKernels.exists_iso_of_isArithmeticToric
#check @DCAG.FieldKernels.exists_iso_pushforward_graph
#check @DCAG.FieldKernels.exists_iso_pushforward_graph_of_baseChange
#check @DCAG.FieldKernels.exists_iso_translationTransform_skyscraperObj
#check @DCAG.FieldKernels.exists_modObj_forall_iso
#check @DCAG.FieldKernels.exists_stalk_dualizingSheaf_equiv_forms
#check @DCAG.FieldKernels.finrank_stalk_dualizingSheaf_eq_one
#check @DCAG.FieldKernels.fourierMukaiComp
#check @DCAG.FieldKernels.fourierMukaiDiagonal
#check @DCAG.FieldKernels.fourierMukaiSwapKernelNatIso
#check @DCAG.FieldKernels.genericSection_mem_pushforwardCanonicalForms_iff_mem_range
#check @DCAG.FieldKernels.graph_genericPoint
#check @DCAG.FieldKernels.injective_stalkSpecializes_dualizingSheaf
#check @DCAG.FieldKernels.integralTransformSkyscraperIso
#check @DCAG.FieldKernels.integralTransformSkyscraperIsoFibre
#check @DCAG.FieldKernels.isArithmeticToric_of_isPartnerKernel
#check @DCAG.FieldKernels.isFinite_baseChangeInclusion_snd
#check @DCAG.FieldKernels.isGorensteinLocalRing_stalk_iff_exists_iso_shift
#check @DCAG.FieldKernels.isIso_baseChangeInclusion_snd
#check @DCAG.FieldKernels.isNormal_of_isPartnerKernel
#check @DCAG.FieldKernels.isNormalizedDualizingComplex_derivedStalk_dualizingComplex
#check @DCAG.FieldKernels.isNormalizedDualizingComplex_stalk_dualizingSheaf_shift
#check @DCAG.FieldKernels.isPartnerKernel_baseChange
#check @DCAG.FieldKernels.isZero_homology_stalk_tensor_dualizingSheaf
#check @DCAG.FieldKernels.leftKernel
#check @DCAG.FieldKernels.nonempty_derivedStalk_genericPoint_iso
#check @DCAG.FieldKernels.nonempty_dualizingComplex_iso_dualizingSheaf_shift
#check @DCAG.FieldKernels.nonempty_iso_diagonal_of_iso_id
#check @DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_fst
#check @DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_snd
#check @DCAG.FieldKernels.nonempty_twistedStructureSheaf_iso_dualizingComplex
#check @DCAG.FieldKernels.preimageFibreInclusionHomeomorph
#check @DCAG.FieldKernels.preimageFibreInclusionSndHomeomorph
#check @DCAG.FieldKernels.pushforwardDualizingSheafIso
#check @DCAG.FieldKernels.residue_stalkMap_snd_eq
#check @DCAG.FieldKernels.rightKernel
#check @DCAG.FieldKernels.ringKrullDim_stalk_eq_of_iso_shift
#check @DCAG.FieldKernels.ringKrullDim_stalk_eq_one_iff_of_isFinite
#check @DCAG.FieldKernels.span_image_stalkImage_eq
#check @DCAG.FieldKernels.swapKernel
#check @DCAG.FieldKernels.swapKernelTransformSkyscraperIso
#check @DCAG.FieldKernels.translationTransform
#check @DCAG.Toric.IsRationalCone.character_smul_torusForm_mem_integralForms
#check @DCAG.Toric.IsStable.isModHom_iff
#check @DCAG.Toric.dlogCharacter
#check @DCAG.Toric.exists_genericSection_mem_canonicalForms_iff_mem_span
#check @DCAG.Toric.exists_isFan
#check @DCAG.Toric.fieldExtension
#check @DCAG.Toric.genericSection_mem_canonicalForms_iff_mem_span
#check @DCAG.Toric.hasPseudoRationalSingularities_of_isToricVariety
#check @DCAG.Toric.instFaithfulFieldExtension
#check @DCAG.Toric.isIso_of_isIso_fieldExtension_map
#check @DCAG.Toric.isStable_iff_le
#check @DCAG.Toric.monoidSubalgebra
#check @DCAG.Toric.opensRange_le_pointLocusFst
#check @DCAG.Toric.singleton_fieldExtensionProj_mem_fpqcPrecoverage
#check @DCAG.Toric.torusForm
#check @Dualizing.injective_evalOne_and_range_le
#check @Dualizing.isDiscreteValuationRing_of_range_evalOne_eq
#print axioms AlgebraicGeometry.Scheme.HasPseudoRationalSingularities
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived
#print axioms AlgebraicGeometry.Scheme.Modules.exists_iso_biprod_of_derivedSupp_eq_union
#print axioms AlgebraicGeometry.Scheme.Modules.exists_iso_skyscraperObj_shift
#print axioms AlgebraicGeometry.Scheme.Modules.isConnected_derivedSupp
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq
#print axioms AlgebraicGeometry.Scheme.eq_univ_of_mem_irreducibleComponents
#print axioms AlgebraicGeometry.Scheme.exists_genericSection_mem_canonicalForms_iff
#print axioms AlgebraicGeometry.Scheme.exists_range_algebraMap_stalk_eq
#print axioms AlgebraicGeometry.Scheme.finrank_kaehlerDifferential_functionField
#print axioms AlgebraicGeometry.Scheme.free_exteriorPower_and_injective_of_isRegularLocalRing_stalk
#print axioms AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_exists_formGerm_eq
#print axioms AlgebraicGeometry.Scheme.pushforwardCanonicalForms_eq_iff
#print axioms AlgebraicGeometry.Scheme.pushforwardCanonicalForms_le
#print axioms AlgebraicGeometry.Scheme.trdeg_functionField_eq
#print axioms AlgebraicGeometry.isVariety_of_smooth_of_grpObj
#print axioms DCAG.CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff
#print axioms DCAG.FieldKernels.IsInducedStalkEquiv
#print axioms DCAG.FieldKernels.IsPartnerKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_fst
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_snd
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingSheaf
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_fourierMukai_skyscraperObj
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel_fourierMukai_skyscraperObj
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_fst_eq
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_snd_eq
#print axioms DCAG.FieldKernels.IsPartnerKernel.invertibleCurveDegree_dualizingSheaf_eq_zero
#print axioms DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusion
#print axioms DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusionSnd
#print axioms DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn_translationTransform
#print axioms DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_iff_of_mem_derivedSupp
#print axioms DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_stalk_of_mem_fibre
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_iff
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_of_forall_degree_ne_zero
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd_iff
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_convolution_rightKernel_iso_diagonal
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_dualizingSheaf_shift
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_of_iso_on_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_leftKernel_iso_rightKernel
#print axioms
    DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_leftKernel_boundedCoherentDerived
#print axioms
    DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_relativeDual_rightKernel_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_rightKernel_convolution_iso_diagonal
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingComplex_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingSheaf_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_mul_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_one_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusFst
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd
#print axioms DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_derivedSupp
#print axioms DCAG.FieldKernels.IsPartnerKernel.swapKernel_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.swapKernel_rightKernel
#print axioms DCAG.FieldKernels.bijective_residue_comp_stalkMap_fst
#print axioms DCAG.FieldKernels.bijective_residue_comp_stalkMap_snd
#print axioms DCAG.FieldKernels.bijective_tensorStalkProduct_dualizingSheaf
#print axioms DCAG.FieldKernels.convolutionAssoc
#print axioms DCAG.FieldKernels.convolutionDiagonal
#print axioms DCAG.FieldKernels.diagonalConvolution
#print axioms DCAG.FieldKernels.dualizingSheafIsoCanonicalForms
#print axioms DCAG.FieldKernels.existsUnique_addEquiv_stalk_dualizingSheaf
#print axioms DCAG.FieldKernels.exists_dualizingSheaf_hom_genericSheaf
#print axioms DCAG.FieldKernels.exists_isInvertible_derivedPullback_dualizingSheaf_iso
#print axioms DCAG.FieldKernels.exists_isInvertible_dualizingSheaf_iso_of_isGorenstein
#print axioms DCAG.FieldKernels.exists_isPartnerKernel_isNormal_not_isNormal
#print axioms DCAG.FieldKernels.exists_isPartnerKernel_not_hasPseudoRationalSingularities
#print axioms DCAG.FieldKernels.exists_isToricVariety
#print axioms DCAG.FieldKernels.exists_isToricVariety_fieldExtension
#print axioms DCAG.FieldKernels.exists_iso_of_isArithmeticToric
#print axioms DCAG.FieldKernels.exists_iso_pushforward_graph
#print axioms DCAG.FieldKernels.exists_iso_pushforward_graph_of_baseChange
#print axioms DCAG.FieldKernels.exists_iso_translationTransform_skyscraperObj
#print axioms DCAG.FieldKernels.exists_modObj_forall_iso
#print axioms DCAG.FieldKernels.exists_stalk_dualizingSheaf_equiv_forms
#print axioms DCAG.FieldKernels.finrank_stalk_dualizingSheaf_eq_one
#print axioms DCAG.FieldKernels.fourierMukaiComp
#print axioms DCAG.FieldKernels.fourierMukaiDiagonal
#print axioms DCAG.FieldKernels.fourierMukaiSwapKernelNatIso
#print axioms DCAG.FieldKernels.genericSection_mem_pushforwardCanonicalForms_iff_mem_range
#print axioms DCAG.FieldKernels.graph_genericPoint
#print axioms DCAG.FieldKernels.injective_stalkSpecializes_dualizingSheaf
#print axioms DCAG.FieldKernels.integralTransformSkyscraperIso
#print axioms DCAG.FieldKernels.integralTransformSkyscraperIsoFibre
#print axioms DCAG.FieldKernels.isArithmeticToric_of_isPartnerKernel
#print axioms DCAG.FieldKernels.isFinite_baseChangeInclusion_snd
#print axioms DCAG.FieldKernels.isGorensteinLocalRing_stalk_iff_exists_iso_shift
#print axioms DCAG.FieldKernels.isIso_baseChangeInclusion_snd
#print axioms DCAG.FieldKernels.isNormal_of_isPartnerKernel
#print axioms DCAG.FieldKernels.isNormalizedDualizingComplex_derivedStalk_dualizingComplex
#print axioms DCAG.FieldKernels.isNormalizedDualizingComplex_stalk_dualizingSheaf_shift
#print axioms DCAG.FieldKernels.isPartnerKernel_baseChange
#print axioms DCAG.FieldKernels.isZero_homology_stalk_tensor_dualizingSheaf
#print axioms DCAG.FieldKernels.leftKernel
#print axioms DCAG.FieldKernels.nonempty_derivedStalk_genericPoint_iso
#print axioms DCAG.FieldKernels.nonempty_dualizingComplex_iso_dualizingSheaf_shift
#print axioms DCAG.FieldKernels.nonempty_iso_diagonal_of_iso_id
#print axioms DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_fst
#print axioms DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_snd
#print axioms DCAG.FieldKernels.nonempty_twistedStructureSheaf_iso_dualizingComplex
#print axioms DCAG.FieldKernels.preimageFibreInclusionHomeomorph
#print axioms DCAG.FieldKernels.preimageFibreInclusionSndHomeomorph
#print axioms DCAG.FieldKernels.pushforwardDualizingSheafIso
#print axioms DCAG.FieldKernels.residue_stalkMap_snd_eq
#print axioms DCAG.FieldKernels.rightKernel
#print axioms DCAG.FieldKernels.ringKrullDim_stalk_eq_of_iso_shift
#print axioms DCAG.FieldKernels.ringKrullDim_stalk_eq_one_iff_of_isFinite
#print axioms DCAG.FieldKernels.span_image_stalkImage_eq
#print axioms DCAG.FieldKernels.swapKernel
#print axioms DCAG.FieldKernels.swapKernelTransformSkyscraperIso
#print axioms DCAG.FieldKernels.translationTransform
#print axioms DCAG.Toric.IsRationalCone.character_smul_torusForm_mem_integralForms
#print axioms DCAG.Toric.IsStable.isModHom_iff
#print axioms DCAG.Toric.dlogCharacter
#print axioms DCAG.Toric.exists_genericSection_mem_canonicalForms_iff_mem_span
#print axioms DCAG.Toric.exists_isFan
#print axioms DCAG.Toric.fieldExtension
#print axioms DCAG.Toric.genericSection_mem_canonicalForms_iff_mem_span
#print axioms DCAG.Toric.hasPseudoRationalSingularities_of_isToricVariety
#print axioms DCAG.Toric.instFaithfulFieldExtension
#print axioms DCAG.Toric.isIso_of_isIso_fieldExtension_map
#print axioms DCAG.Toric.isStable_iff_le
#print axioms DCAG.Toric.monoidSubalgebra
#print axioms DCAG.Toric.opensRange_le_pointLocusFst
#print axioms DCAG.Toric.singleton_fieldExtensionProj_mem_fpqcPrecoverage
#print axioms DCAG.Toric.torusForm
#print axioms Dualizing.injective_evalOne_and_range_le
#print axioms Dualizing.isDiscreteValuationRing_of_range_evalOne_eq
