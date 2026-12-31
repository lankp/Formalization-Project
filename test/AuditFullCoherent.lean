/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the modules of `DerivedCategoriesAndAlgebraicGeometryFull` on coherent complexes
and regularity

The `#print axioms` lines of the declarations of the modules of
`library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean` on bounded
coherent complexes of algebraic spaces, their localizations and classical generators, the regular
locus, and smoothness and perfect Fourier–Mukai kernels; each must report only `propext`,
`Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
-/

-- [Lan26g, Remark 4.5 and Lemma 4.8]
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/AffineCounit.lean`,
-- `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Localization/`)
#print axioms DCAG.AlgebraicSpace.exists_mono_isCoherent_isIso_modulePullback_map
#print axioms AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackQComparison_of_isFlat
#print axioms AlgebraicGeometry.Space.isIso_smallEtaleDerivedModuleAdjunction_counit_app_single
#print axioms
    DCAG.AlgebraicSpace.isIso_pullPushAdj_counit_app_of_forall_isQuasicoherentOnSite
#print axioms MilnorPatching.isBaseChangeAlong_of_isLocalization
#print axioms AlgebraicGeometry.Space.isIso_of_bijective_app_of_isIso_hom
#print axioms AlgebraicGeometry.Space.isIso_modulePullbackAdjunction_counit_app_of_isLocalization
#print axioms
    DCAG.AlgebraicSpace.isIso_modulePullbackAdjunction_counit_app_of_isPullback_stalkHom
#print axioms DCAG.AlgebraicSpace.isIso_pullPushAdj_counit_app_of_isPullback
#print axioms DCAG.AlgebraicSpace.isIso_pullPushAdj_counit_app_of_isPullback_stalkHom
#print axioms DCAG.AlgebraicSpace.essSurj_pullDbCoh_of_isPullback_stalkHom

-- [GL26b, Section 5]: regularity, perfect complexes and smoothness
-- (`library/TopicsForDerivedCategoriesInGeometry/Perfectness/`,
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/`,
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/`)
#print axioms DCAG.AlgebraicSpace.exists_representative_isClosedImmersion
#print axioms DCAG.Perfectness.isAffineSpace_and_isRegularSpace_of_isPullback
#print axioms DCAG.Perfectness.perf_push_structureObj_of_isPullback
#print axioms AlgebraicGeometry.exists_finite_iso_coproduct_spectra_of_etale
#print axioms IsRegularLocalRing.of_isPerfectModule_residueField
#print axioms IsRegularLocalRing.of_surjective_of_isPerfect
#print axioms DCAG.Perfectness.isPerfect_single_restrictScalars_of_perf_push
#print axioms DCAG.Perfectness.perf_push_of_dbCoh_of_isPullback_stalkHom
#print axioms AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_SpecMap_residue
#print axioms DCAG.BaseChange.dbCoh_push_structureObj_of_isClosedImmersion
#print axioms DCAG.Perfectness.isRegularLocalRing_stalk_of_perf_push
#print axioms DCAG.Perfectness.isRegularSpace_iff_perf_eq_dbCoh
#print axioms DCAG.Invariance.isFourierMukaiKernel_iff_isEquivalenceOn_dqc
#print axioms DCAG.Invariance.exists_isFourierMukaiKernel_iff_areFourierMukaiPartners
#print axioms DCAG.Invariance.IsFourierMukaiKernel.diagKernel
#print axioms DCAG.Invariance.isSmoothHom_iff_of_isFourierMukaiKernel
#print axioms DCAG.Perfectness.perf_of_forall_perf_pull_fibre
#print axioms DCAG.Invariance.not_perf_of_not_isRegularSpace
#print axioms DCAG.Invariance.isSmoothHom_iff_perf
#print axioms DCAG.Invariance.isSmoothHom_tfae_perf
#print axioms DCAG.Curves.InseparableGenus.not_isRegularLocalRing_planeCubicSingularPoint
#print axioms DCAG.Curves.InseparableGenus.not_smooth_negPlaneCubicCurve
#print axioms DCAG.Curves.InseparableGenus.isRegular_negPlaneCubicCurve
#print axioms DCAG.Examples.isRegularSpace_and_not_isSmoothHom_and_not_perf
#print axioms DCAG.Examples.not_perf_of_not_smooth
#print axioms DCAG.Examples.nonempty_transformOver_diagKernel_overFieldHom_iso
#print axioms AlgebraicGeometry.smooth_iff_isGeometricallyRegular
#print axioms DCAG.Examples.perf_ne_dbCoh_dualNumber
#print axioms DCAG.Examples.not_perf_diagKernel_dualNumber
#print axioms DCAG.Examples.isSmoothHom_and_perf_diagKernel_id

-- [Lan26g, Lemma 4.8] for the spectrum of a local ring
#print axioms DCAG.AlgebraicSpace.essSurj_pullDbCoh_stalkHom
#print axioms AlgebraicGeometry.Space.isIso_modulePullbackAdjunction_counit_app_of_isIso_derived

-- [Lan26g, Lemmas 3.2, 3.3, 3.6 and 3.8] and [IT19, Lemma 2.9]
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Coherent/`,
-- `library/TopicsForDerivedCategoriesInGeometry/Perfectness/`)
#print axioms AlgebraicGeometry.Space.range_pointsMap_ι_schemeTheoreticUnion
#print axioms AlgebraicGeometry.Space.exists_closedSubspace_range_eq_iUnion
#print axioms DCAG.AlgebraicSpace.triangEnvelope_map_push_dbCoh_le
#print axioms DCAG.AlgebraicSpace.dbCohSupported_range_eq_triangEnvelope
#print axioms DCAG.AlgebraicSpace.triangEnvelope_biproduct_push_eq_dbCoh
#print axioms CategoryTheory.ObjectProperty.triangEnvelopeIter_of_triangEnvelopeIter_map
#print axioms DCAG.Perfectness.isRegularLocalRing_iff_mem_perfectLocus
#print axioms DCAG.Perfectness.isJ1_of_generates_singularityCategory

-- [Lan26c, Lemmas A.3, A.4, A.5 and Proposition 1.4]
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Coherent/`)
#print axioms Module.CountablyGenerated.of_injective
#print axioms Module.CountablyGenerated.of_exact
#print axioms Module.CountablyGenerated.of_finiteType
#print axioms AlgebraicGeometry.Space.exists_monotone_isCoherent_forall_le_imp_eq_top
#print axioms AlgebraicGeometry.Space.isWeakSerreClass_isCountablyGenerated
#print axioms AlgebraicGeometry.Space.IsCountablyGenerated.modulePushforward
#print axioms AlgebraicGeometry.Space.derivedCategoryB_isCountablyGenerated_derivedPushforward
#print axioms CochainComplex.quasiIso_of_isColimit_mappingConeFunctor
#print axioms DerivedCategory.exists_sequence_distTriang_of_colimit
#print axioms DerivedCategory.isSequentialColimit_of_sequentialUnions
#print axioms DerivedCategory.IsSequentialColimit.exists_isHomotopyColimitWith
#print axioms
    CategoryTheory.Pretriangulated.IsHomotopyColimitWith.exists_comp_eq_and_exists_comp_map_eq_zero
#print axioms DCAG.AlgebraicSpace.homCommutesWithSequentialColimits_isCoherent
#print axioms DCAG.AlgebraicSpace.exists_isHomotopyColimitWith_of_isCountablyGenerated
#print axioms CategoryTheory.Adjunction.isLocalization_lift_ι_comp_of_le
#print axioms DCAG.AlgebraicSpace.exists_dbCoh_nonempty_pull_iso
#print axioms DCAG.AlgebraicSpace.isLocalization_lift_ι_comp_pull
#print axioms DCAG.AlgebraicSpace.isLocalization_lift_ι_comp_pull_of_isClosed
#print axioms DCAG.AlgebraicSpace.exists_dbCoh_nonempty_retract_pull
#print axioms AlgebraicGeometry.Space.exists_forall_isIso_of_isColimit_of_mono
#print axioms DerivedCategory.exists_isColimit_homologyFunctor_of_isHomotopyColimitWith

-- [Lan26g, Remark 3.5, Lemma 3.6, Proposition 3.9 and Corollary 3.10]
-- (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Regularity/JConditions.lean`,
-- `library/TopicsForDerivedCategoriesInGeometry/Perfectness/`)
#print axioms DCAG.AlgebraicSpace.tfae_mem_regularLocus
#print axioms DCAG.AlgebraicSpace.image_ptsMap_regularLocus
#print axioms DCAG.Perfectness.isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq
#print axioms DCAG.AlgebraicSpace.isJ2_yonedaSpace
#print axioms DCAG.Perfectness.exists_triangEnvelope_singleton_eq_of_isJ0
#print axioms DCAG.Perfectness.forall_isJ0_iff_forall_exists_triangEnvelope_singleton_eq
#print axioms DCAG.Perfectness.exists_triangEnvelope_singleton_eq_of_isJ2
#print axioms DCAG.AlgebraicSpace.isJ0_fieldSpace

-- Classical generators of the perfect complexes
-- (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/PerfectKernel.lean`)
#print axioms DCAG.Invariance.exists_triangEnvelope_eq_perf
#print axioms DCAG.Invariance.isCompactGeneratorQc_of_triangEnvelope_eq_perf

-- [Nee23, Lemma 6.9]
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/ProjectiveBundleEmbedding.lean`)
#print axioms DCAG.Duality.exists_isImmersion_projectiveBundle
#print axioms AlgebraicGeometry.Space.isQuasiAffineHom_of_isQuasiAffine_source
#print axioms AlgebraicGeometry.Space.symmetricAlgebraBounded_of_isFinitePresentationOnSite
#print axioms AlgebraicGeometry.Space.exists_isImmersion_symmetricSpec
#print axioms AlgebraicGeometry.Space.exists_subset_range_val_app_of_isColimit
#print axioms AlgebraicGeometry.Space.linearFormEquiv_homMk_comp
#print axioms AlgebraicGeometry.Space.exists_addUnitQuotient_isEquivalent_iff
#print axioms AlgebraicGeometry.Space.exists_comp_toCompletion_eq_iff
#print axioms AlgebraicGeometry.Space.isOpenImmersion_toCompletion
#print axioms AlgebraicGeometry.Space.toCompletion_comp

-- [Nee23, Theorem 6.10]
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/TorDimensionLocus.lean`)
#print axioms DCAG.Duality.baseChange_of_hasFiniteTorDimension
#print axioms DCAG.Duality.baseChange_of_isOpenImmersion
#print axioms DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isOpenImmersion
-- [Nee23, Propositions 9.12 (i), 11.13 (i) and 13.11]
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/`)
#print axioms DCAG.Duality.isIso_rho_app_of_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_pullQc_map_shriekBaseChange_app_of_hasFiniteTorDimension
#print axioms DCAG.Duality.isIso_pullQc_map_sigma_of_hasFiniteTorDimension
#print axioms DCAG.Duality.exists_compactifiedChart
#print axioms DCAG.Duality.exists_closures
#print axioms DCAG.Duality.exists_compactifications
#print axioms AlgebraicGeometry.Space.isProper_projectiveBundleπ
#print axioms AlgebraicGeometry.Space.isProjectiveOverAffine_projectiveBundleπ
#print axioms AlgebraicGeometry.Space.IsProjectiveOverAffine.comp_of_isPullback
