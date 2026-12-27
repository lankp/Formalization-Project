/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiExamples

/-!
# Axiom audit of the examples

The `#print axioms` lines of the main results of `FourierMukaiExamples/`; each must report only
`propext`, `Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
-/

-- The recollement of an open subspace (`FourierMukaiExamples/Recollement/OpenImmersion.lean`)
#print axioms FourierMukai.Examples.exists_recollement_openPointsSubspace
#print axioms FourierMukai.Examples.hasGluingSetupModel_openPointsSubspace
#print axioms FourierMukai.Examples.exists_isOpen_nonempty_compl_nonempty_specInt
#print axioms FourierMukai.Examples.isNoetherianSpace_specInt
-- Kernels of equivalences (`FourierMukaiExamples/Kernels/Equivalence.lean`)
#print axioms FourierMukai.Examples.isRelPerfOver_of_isFourierMukaiKernel
#print axioms FourierMukai.Examples.isRelPerfOver_rightAdjointKernel_of_isFourierMukaiKernel
#print axioms FourierMukai.Examples.isRelPerfOver_diagKernel
-- Kernels over a base with two parts (`FourierMukaiExamples/Kernels/OpenClosed.lean`)
#print axioms FourierMukai.Examples.dbCoh_and_isRelPerfOver_partKernel
#print axioms FourierMukai.Examples.FMLocus_partKernel
#print axioms
  FourierMukai.Examples.fullyFaithfulOn_and_not_isEquivalenceOn_transformOver_structureObj
#print axioms FourierMukai.Examples.exists_isNoetherianSpace_isClopen_nonempty_compl_nonempty
-- The identity functor of a projective bundle
-- (`FourierMukaiExamples/Kernels/ProjectiveBundle.lean`)
#print axioms FourierMukai.Examples.nonempty_transformSg_diagKernel_iso
#print axioms FourierMukai.Examples.equivalenceLocus_diagKernel
#print axioms FourierMukai.Examples.exists_dsg_projectiveBundle_not_isZero
#print axioms FourierMukai.Examples.isQuasiExcellentSpace_and_not_isRegular_dualNumberObject
#print axioms FourierMukai.Examples.exists_dsg_projectiveSpace_not_isZero
-- The cuspidal cubic (`FourierMukaiExamples/Schemes/CuspidalCubic.lean`)
#print axioms FourierMukai.Examples.isQuasiExcellentSpace_cuspObject
#print axioms FourierMukai.Examples.regularLocus_cuspObject_nonempty_and_ne_univ
#print axioms FourierMukai.Examples.exists_specializes_mem_regularLocus_and_notMem
#print axioms FourierMukai.Examples.isCohenMacaulay_cuspObject
#print axioms FourierMukai.Examples.dimension_cuspObject_and_isEquidimensional
-- The locus of the zero kernel (`FourierMukaiExamples/Kernels/ZeroKernel.lean`)
#print axioms FourierMukai.Examples.equivalenceLocus_id_eq_regularLocus
#print axioms FourierMukai.Examples.equivalenceLocus_cuspObject_nonempty_and_ne_univ
-- The dual numbers (`FourierMukaiExamples/Schemes/DualNumbers.lean`)
#print axioms FourierMukai.Examples.isQuasiPerfect_and_isRelativelyPerfect_of_isRegularSpace
#print axioms FourierMukai.Examples.syntomic_specMap_dualNumber
#print axioms FourierMukai.Examples.not_smooth_specMap_dualNumber
#print axioms FourierMukai.Examples.exists_isRelativelyPerfect_and_not_perf
#print axioms FourierMukai.Examples.exists_isDerivedReflexive_and_not_perf
#print axioms FourierMukai.Examples.isDualizingComplexOnSpace_upperShriek_dualNumberHom
#print axioms FourierMukai.Examples.nonempty_serreFunctor_dualNumberHom
#print axioms FourierMukai.Examples.extensionHom_properties
-- Two points and their exchange (`FourierMukaiExamples/Schemes/TwoPoints.lean`)
#print axioms FourierMukai.Examples.isEmpty_pull_partObj_iso
#print axioms FourierMukai.Examples.nontrivial_connectedComponents_twoPoints
#print axioms FourierMukai.Examples.pullDbCoh_properties_of_iso
#print axioms FourierMukai.Examples.exchange_hom_comp_overFieldHom
#print axioms FourierMukai.Examples.isEmpty_dbCohMap_pull_exchange_iso
-- The square of two open subspaces (`FourierMukaiExamples/Recollement/DistinguishedSquare.lean`)
#print axioms FourierMukai.Examples.isElementaryDistinguishedSquare_of_union_eq_univ
#print axioms FourierMukai.Examples.exists_isOpen_union_eq_univ_specInt
-- Hypersurfaces (`FourierMukaiExamples/Schemes/Hypersurfaces.lean`)
#print axioms FourierMukai.Examples.torIndependent_of_ker_eq_span_singleton
#print axioms FourierMukai.Examples.torIndependent_specMap_of_ker_eq_span_singleton
#print axioms FourierMukai.Examples.exists_quotientHom_eq_iff
#print axioms FourierMukai.Examples.isProperHom_hypersurfaceι
#print axioms FourierMukai.Examples.hasGlobalFiniteTorDimension_hypersurfaceι
#print axioms FourierMukai.Examples.not_isFlatHom_hypersurfaceι
#print axioms FourierMukai.Examples.torIndependent_hypersurfaceι
#print axioms FourierMukai.Examples.mvPolynomial_fin_two_properties
#print axioms FourierMukai.Examples.exists_quotientHom_eq
#print axioms FourierMukai.Examples.not_hasGlobalFiniteTorDimension_of_isRegularSpace
#print axioms FourierMukai.Examples.not_hasGlobalFiniteTorDimension_hypersurfaceι_eps
-- Projective space over a field (`FourierMukaiExamples/Schemes/ProjectiveSpace.lean`)
#print axioms FourierMukai.Examples.not_isFinite_of_topologicalKrullDim_pos
#print axioms FourierMukai.Examples.topologicalKrullDim_projectiveSpaceOver
#print axioms FourierMukai.Examples.projectiveSpaceOver_properties
#print axioms FourierMukai.Examples.exists_isClosedImmersion_fromSpecResidueField
#print axioms FourierMukai.Examples.isClosedImmersion_closedSubschemeι
#print axioms FourierMukai.Examples.isFinite_closedSubschemeι_comp
#print axioms FourierMukai.Examples.not_isFinite_overFieldHom
#print axioms FourierMukai.Examples.dbCohSupported_push_closedSubschemeι
-- The direct image along an open and closed immersion of schemes
-- (`FourierMukaiExamples/Schemes/OpenClosedPushforward.lean`)
#print axioms FourierMukai.Examples.linear_pushforwardDbCoh
#print axioms FourierMukai.Examples.full_and_faithful_pushforwardDbCoh
#print axioms FourierMukai.Examples.derivedSupp_restrictFunctor
#print axioms FourierMukai.Examples.derivedSupp_skyscraperObj
#print axioms FourierMukai.Examples.isEquivalence_pushforwardDbCoh
#print axioms FourierMukai.Examples.not_isEquivalence_pushforwardDbCoh
#print axioms FourierMukai.Examples.isEmpty_pushforwardDbCoh_iso_id
#print axioms FourierMukai.Examples.isLocalCompleteIntersection_coprod
#print axioms FourierMukai.Examples.exists_fullyFaithful_and_not_isEquivalence
#print axioms FourierMukai.Examples.exists_isEquivalence_and_isEmpty_iso_id
-- Projective space over the dual numbers
-- (`FourierMukaiExamples/Schemes/ProjectiveDualNumbers.lean`)
#print axioms FourierMukai.Examples.isCohenMacaulay_yonedaSpace
#print axioms FourierMukai.Examples.isCohenMacaulay_projectiveBundleObject
#print axioms FourierMukai.Examples.isProperHom_projectiveSpaceObject_and_not_isRegularSpace
#print axioms FourierMukai.Examples.isCohenMacaulay_projectiveSpaceObject
#print axioms FourierMukai.Examples.topologicalKrullDim_projectiveSpaceObject_and_isEquidimensional
-- Flat base change for the identity of the base (`FourierMukaiExamples/BaseChange/BaseSpace.lean`)
#print axioms FourierMukai.Examples.exists_isPullback_isPerfect_baseSpace
-- Flat base change for projective space (`FourierMukaiExamples/BaseChange/ProjectiveSpace.lean`)
#print axioms FourierMukai.Examples.isIso_upperTimesBaseChange_app_projectiveSpace
#print axioms FourierMukai.Examples.exists_isFlat_not_isIso
-- Suprema of complexes in one degree (`FourierMukaiExamples/AlgebraicSpace/PointwiseSup.lean`)
#print axioms FourierMukai.Examples.sup_singleFunctor_obj
#print axioms FourierMukai.Examples.sup_singleFunctor_field
#print axioms FourierMukai.Examples.supAt_singleFunctor_obj
#print axioms FourierMukai.Examples.supAt_structureSheaf_fieldSpace
-- The derived category of vector spaces is indecomposable
-- (`FourierMukaiExamples/OrthogonalDecomposition/VectorSpaces.lean`)
#print axioms FourierMukai.Examples.isIndecomposable_moduleCat_field
#print axioms FourierMukai.Examples.isOrthogonalDecomposition_top_and_isIndecomposable
-- Relative perfectness (`FourierMukaiExamples/Kernels/RelativelyPerfect.lean`)
#print axioms FourierMukai.Examples.not_isRelativelyPerfect_structureDerived_hypersurfaceι_eps
#print axioms FourierMukai.Examples.transformOver_structureObj_hypersurfaceι_eps
#print axioms FourierMukai.Examples.isRelPerfOver_baseChangeKernel_diagKernel_dualNumber
-- Kernels after extensions of the base field (`FourierMukaiExamples/Kernels/FieldExtension.lean`)
#print axioms FourierMukai.Examples.extensionTransformSg_projectiveSpaceObject
-- The arithmetic conic (`FourierMukaiExamples/Kernels/ArithmeticConic.lean`)
#print axioms FourierMukai.Examples.ArithmeticConic.equivalenceLocus_baseChange_openPointsSubspace
#print axioms FourierMukai.Examples.ArithmeticConic.isRegularSpace_and_exists_not_isZero_dsg
-- Two thickenings of a point (`FourierMukaiExamples/Schemes/SquareZero.lean`)
#print axioms FourierMukai.Examples.hasPolynomialExtGrowth_dualNumber
#print axioms FourierMukai.Examples.exists_not_hasPolynomialExtGrowth_doublePoint
-- The pullback to projective space (`FourierMukaiExamples/Schemes/ProjectivePullback.lean`)
#print axioms FourierMukai.Examples.boundedCoherentPullback_projectiveSpace_dualNumber
-- One theorem more of the open and closed subspaces, and of `Spec ℤ`
#print axioms FourierMukai.Examples.fibreTransform_structureObj
#print axioms FourierMukai.Examples.exists_not_isZero_and_isWeaklyApproximable_and_isCoherent_dqcZ
-- `FourierMukaiExamples/AlgebraicSpace/Coherence.lean`
#print axioms FourierMukai.Examples.derivedCategoryBBounded_coh_of_isZero
#print axioms FourierMukai.Examples.dplusCoh_of_isZero
#print axioms FourierMukai.Examples.hasEtaleLocalProperty_baseSpace
#print axioms FourierMukai.Examples.coherence_etaleLocal_nonVacuity
-- `FourierMukaiExamples/AlgebraicSpace/InternalHom.lean`
#print axioms FourierMukai.Examples.DplusQc_of_isZero
#print axioms FourierMukai.Examples.zeroQc
#print axioms FourierMukai.Examples.exists_coherator_affine
#print axioms
  FourierMukai.Examples.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity
#print axioms FourierMukai.Examples.tensorSheafHomIso_nonVacuity
#print axioms FourierMukai.Examples.isIso_qcHomPullbackMap_coheratorAdj_of_perf_nonVacuity
#print axioms FourierMukai.Examples.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso_nonVacuity
#print axioms FourierMukai.Examples.nonVacuity_isIso_qcHomPullbackMap_of_isPseudoCoherent
-- `FourierMukaiExamples/AlgebraicSpace/OverRat.lean`
#print axioms FourierMukai.Examples.isOverRat_spec_rat
#print axioms FourierMukai.Examples.not_isOverRat_fieldSpace
#print axioms FourierMukai.Examples.not_isOverRat_spec_zmod

-- `FourierMukaiExamples/AlgebraicSpace/Points.lean`
#print axioms FourierMukai.Examples.specSpace
#print axioms FourierMukai.Examples.isAbsolutelyQuasiSeparated_specSpace
#print axioms FourierMukai.Examples.ofHom_represents_of_mem_range_nonVacuity
#print axioms FourierMukai.Examples.isQuasiAffineHom_of_isQuasiAffine_nonVacuity
#print axioms FourierMukai.Examples.isZero_pull_iff_of_point_eq_nonVacuity
-- `FourierMukaiExamples/AlgebraicSpace/Regular.lean`
#print axioms FourierMukai.Examples.isNoetherianSpace_yonedaSpace_of_isRegularRing
#print axioms FourierMukai.Examples.isRegularAt_yonedaSpace_of_isRegularRing
-- `FourierMukaiExamples/BaseChange/Properness.lean`
#print axioms FourierMukai.Examples.isQuasiPerfect_of_isRelativelyPerfect_nonVacuity
#print axioms FourierMukai.Examples.exists_isGE_iff_hom_shift_eq_zero_nonVacuity
#print axioms FourierMukai.Examples.exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine
-- `FourierMukaiExamples/BaseChange/RelativeDual.lean`
#print axioms FourierMukai.Examples.isIso_relativeDualBaseChange_nonVacuity
-- `FourierMukaiExamples/Duality/BaseChange.lean`
#print axioms FourierMukai.Examples.isIso_chi_and_isIso_sigma_of_perf_nonVacuity
#print axioms FourierMukai.Examples.baseObj
#print axioms FourierMukai.Examples.isIso_upperTimesBaseChange_app_nonVacuity
#print axioms FourierMukai.Examples.upperTimesBaseChange_open_nonVacuity
#print axioms FourierMukai.Examples.upperTimesBaseChange_open_perfect_nonVacuity
#print axioms FourierMukai.Examples.upperTimesBaseChange_isIso_nonVacuity
#print axioms FourierMukai.Examples.compactificationHom_nonVacuity
#print axioms FourierMukai.Examples.upperShriek_independence_nonVacuity
#print axioms FourierMukai.Examples.upperTimesBaseChange_etale_nonVacuity
#print axioms FourierMukai.Examples.upperTimesBaseChange_etale_perfect_nonVacuity
#print axioms FourierMukai.Examples.isIso_rho_app_of_dplusQc_nonVacuity
#print axioms FourierMukai.Examples.isIso_shriekBaseChange_app_nonVacuity
#print axioms FourierMukai.Examples.isIso_rho_app_of_isProper_nonVacuity
#print axioms FourierMukai.Examples.isIso_rho_app_of_isProper_comp_nonVacuity
#print axioms FourierMukai.Examples.nagata_nonVacuity
#print axioms FourierMukai.Examples.upperTimesBaseChange_flat_nonVacuity
-- `FourierMukaiExamples/Duality/RepresentedCoherent.lean`
#print axioms FourierMukai.Examples.dplusCoh_representedRightAdjoint_nonVacuity
#print axioms FourierMukai.Examples.exists_compactification_dplusCoh_upperShriek_nonVacuity
#print axioms FourierMukai.Examples.dplusCoh_upperShriek_obj_nonVacuity
-- `FourierMukaiExamples/Duality/SerreFunctor.lean`
#print axioms FourierMukai.Examples.nonempty_serreFunctor_id
-- `FourierMukaiExamples/EllipticFibration/GenusOneCurve.lean`
#print axioms FourierMukai.Examples.curveXCubedMinusX
#print axioms FourierMukai.Examples.isUnit_Δ_curveXCubedMinusX
#print axioms FourierMukai.Examples.isGenusOneCurve_curveXCubedMinusX
#print axioms FourierMukai.Examples.isGenusOneCurve_nonVacuity
-- `FourierMukaiExamples/EllipticFibration/IdentityMorphism.lean`
#print axioms FourierMukai.Examples.isEmpty_points_of_isEmpty
#print axioms FourierMukai.Examples.isEllipticFibration_id_of_isEmpty
#print axioms FourierMukai.Examples.nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity
-- `FourierMukaiExamples/EllipticFibration/PlaneCubic.lean`
#print axioms FourierMukai.Examples.contains_specRat
#print axioms FourierMukai.Examples.curveProjection
#print axioms FourierMukai.Examples.contains_curve
#print axioms FourierMukai.Examples.curveObj
#print axioms FourierMukai.Examples.curveHom
#print axioms FourierMukai.Examples.ellipticFibrationXCubedMinusX
#print axioms FourierMukai.Examples.ratPoint
#print axioms FourierMukai.Examples.ratPoint_hom
#print axioms FourierMukai.Examples.isEllipticFibration_ellipticFibrationXCubedMinusX
#print axioms FourierMukai.Examples.isEllipticFibration_nonVacuity
-- `FourierMukaiExamples/Invariance/ZeroObject.lean`
#print axioms FourierMukai.Examples.homBoundedBelow_of_isZero
#print axioms FourierMukai.Examples.homologicallyFinite_of_isZero
#print axioms FourierMukai.Examples.genAisle_of_isZero
#print axioms FourierMukai.Examples.approximable_of_mem
#print axioms FourierMukai.Examples.nonVacuity_isEquivalenceOn_tfae
-- `FourierMukaiExamples/Kernels/Composition.lean`
#print axioms FourierMukai.Examples.nonempty_transformOver_diagKernel_iso_nonVacuity
#print axioms FourierMukai.Examples.nonempty_transformOver_comp_iso_convolution_nonVacuity
-- `FourierMukaiExamples/Openness/FibreTransform.lean`
#print axioms FourierMukai.Examples.fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity
#print axioms FourierMukai.Examples.descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity
-- `FourierMukaiExamples/Openness/Locus.lean`
#print axioms FourierMukai.Examples.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity
#print axioms FourierMukai.Examples.perfectFibreLocus_of_isZero
#print axioms FourierMukai.Examples.nonVacuity_openPointsSubspace
-- `FourierMukaiExamples/Perfectness/Locality.lean`
#print axioms FourierMukai.Examples.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull
#print axioms FourierMukai.Examples.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull
#print axioms FourierMukai.Examples.nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull
-- `FourierMukaiExamples/PoincareBundle/AbelianVariety.lean`
#print axioms FourierMukai.Examples.isCurve_projectionOf
#print axioms FourierMukai.Examples.exists_isAbelianVariety_topologicalKrullDim_eq_one
-- `FourierMukaiExamples/PreferredEquivalence/Recollement.lean`
#print axioms FourierMukai.Examples.zeroSub_coprod_eq
#print axioms FourierMukai.Examples.glued_tStructure_of_recollement_nonVacuity_zero
#print axioms FourierMukai.Examples.glued_tStructure_of_recollement_nonVacuity_affine
#print axioms
  FourierMukai.Examples.isCompactObject_and_isZeroDetecting_pullZ_obj_of_factorization_nonVacuity
#print axioms FourierMukai.Examples.push_mem_dqc_supportedOn_nonVacuity
#print axioms FourierMukai.Examples.pec_of_isElementaryDistinguishedSquare_nonVacuity
-- `FourierMukaiExamples/Reflexivity/ZeroObject.lean`
#print axioms FourierMukai.Examples.isZero_sheafHomObj_right
#print axioms FourierMukai.Examples.isBoundedPseudoCoherent_of_isZero
#print axioms FourierMukai.Examples.isDerivedReflexive_zero
#print axioms FourierMukai.Examples.tfae_isDerivedReflexive_pull_hypotheses_satisfiable
#print axioms
  FourierMukai.Examples.isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable
#print axioms
  FourierMukai.Examples.dbCoh_upperShriek_structureQcObj_of_isFlatHom_hypotheses_satisfiable
#print axioms FourierMukai.Examples.tfae_isDerivedReflexive_nonempty_iso_pull_nonVacuity
-- `FourierMukaiExamples/RelativelyPerfect/IdentityMorphism.lean`
#print axioms FourierMukai.Examples.id_properties
#print axioms FourierMukai.Examples.nonVacuity_isRelativelyPerfect
-- `FourierMukaiExamples/RelativelyQuasiPerfect/Adjoint.lean`
#print axioms FourierMukai.Examples.nonVacuity_pushTensorQcHomDualizingAdjPullTensor
-- `FourierMukaiExamples/RelativelyQuasiPerfect/IdentityMorphism.lean`
#print axioms FourierMukai.Examples.isQcqsHom_id
#print axioms FourierMukai.Examples.pushQcQcHomUpperTimesIso_nonVacuity
#print axioms FourierMukai.Examples.isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity
#print axioms
  FourierMukai.Examples.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc_nonVacuity
-- `FourierMukaiExamples/RelativelyQuasiPerfect/Preservation.lean`
#print axioms FourierMukai.Examples.isZero_iff_isZero_push_tensorObj_nonVacuity
#print axioms FourierMukai.Examples.exists_isGE_upperShriek_obj_nonVacuity
#print axioms FourierMukai.Examples.isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity
#print axioms FourierMukai.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity
#print axioms
  FourierMukai.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity
-- `FourierMukaiExamples/RelativelyQuasiPerfect/UpperShriekPullback.lean`
#print axioms FourierMukai.Examples.isIso_tensorComparisonQc_of_perf_nonVacuity
#print axioms FourierMukai.Examples.isIso_tensorComparisonQc_structureObj_nonVacuity
-- `FourierMukaiExamples/SphericalTwist/SpanningFamily.lean`
#print axioms FourierMukai.Examples.exists_finset_forall_eq_sum_comp
#print axioms FourierMukai.Examples.evaluationDataZero
#print axioms FourierMukai.Examples.isEquivalence_id_of_spanning
-- `FourierMukaiExamples/TateResolution/ExteriorAlgebra.lean`
#print axioms FourierMukai.Examples.isRegularCycleSequence_ι_one
#print axioms FourierMukai.Examples.isHomologyGeneratedFrom_ι_one
#print axioms FourierMukai.Examples.exteriorDatum
#print axioms FourierMukai.Examples.exists_eq_ι_mul_add_smul
#print axioms FourierMukai.Examples.exteriorGenerator
#print axioms FourierMukai.Examples.isRegularSequence_exteriorGenerator
#print axioms FourierMukai.Examples.isQuasiIso_id
#print axioms FourierMukai.Examples.isIrredundant_cycleTowerBase_one
#print axioms FourierMukai.Examples.isHomologyGenerated_cycleTowerBase_one
#print axioms FourierMukai.Examples.exists_isAcyclicClosure_field
-- `FourierMukaiExamples/WeakApproximability/Recollement.lean`
#print axioms FourierMukai.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_zero
#print axioms
  FourierMukai.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero
#print axioms FourierMukai.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_affine
#print axioms
  FourierMukai.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero_D
#print axioms FourierMukai.Examples.isCompactAb_zero_D
#print axioms FourierMukai.Examples.exists_isCompactAb_and_isZeroDetecting_dqcZ
#print axioms FourierMukai.Examples.exists_isCompactAb_dqcZ_representedSpace
-- `FourierMukaiExamples/AlgebraicSpace/Conservative.lean`
#print axioms FourierMukai.Examples.nonVacuity_faithfullyFlat
#print axioms FourierMukai.Examples.nonVacuity_tfae_isZero_pull
#print axioms FourierMukai.Examples.nonVacuity_isQuasiAffineHom_of_comp_of_diagonal
#print axioms FourierMukai.Examples.nonVacuity_isZero_of_isZero_push_of_factorization
#print axioms FourierMukai.Examples.nonVacuity_isZero_of_isZero_push_of_isQuasiAffineHom
-- `FourierMukaiExamples/AlgebraicSpace/DerivedFibre.lean`
#print axioms FourierMukai.Examples.nonVacuity_supp_eq_derivedFibreSupport
#print axioms FourierMukai.Examples.not_isZero_extendScalars_single_self
-- `FourierMukaiExamples/AlgebraicSpace/Invertible.lean`
#print axioms FourierMukai.Examples.isInvertible_iff_exists_isInvertible_pull_nonVacuity
-- `FourierMukaiExamples/AlgebraicSpace/Supported.lean`
#print axioms FourierMukai.Examples.nonVacuity_base
#print axioms FourierMukai.Examples.isAffine_terminal
#print axioms FourierMukai.Examples.dqcZ_compactlyGenerated_nonVacuity
#print axioms FourierMukai.Examples.nonVacuity_detectsBelowUniformly_affine
#print axioms FourierMukai.Examples.nonVacuity_detectsBelowUniformly
#print axioms FourierMukai.Examples.nonVacuity_tStructureEquivalent_of_detectsBelowUniformly
#print axioms FourierMukai.Examples.quasiCoherentSupported_compactlyGenerated_nonVacuity
-- `FourierMukaiExamples/AlgebraicSpace/SupportedScheme.lean`
#print axioms FourierMukai.Examples.derivedQuasiCoherent_compactlyGenerated_nonVacuity
#print axioms FourierMukai.Examples.quasiCoherentSupportedEquivalence_generator_nonVacuity
-- `FourierMukaiExamples/BaseChange/BoundedCoherent.lean`
#print axioms FourierMukai.Examples.nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom
#print axioms FourierMukai.Examples.nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh
#print axioms FourierMukai.Examples.nonVacuity_dbCohSupported_push_of_isProper
#print axioms FourierMukai.Examples.nonVacuity_transformOver_preserves_dbCoh_of_isZero
#print axioms FourierMukai.Examples.nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem
#print axioms FourierMukai.Examples.isFlatHom_and_isSurjective_id
#print axioms FourierMukai.Examples.nonVacuity_isRelPerfOver_of_baseChangeKernel
#print axioms FourierMukai.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf
-- `FourierMukaiExamples/BaseChange/Cube.lean`
#print axioms FourierMukai.Examples.isIso_beta_app_of_isFlat_nonVacuity
#print axioms FourierMukai.Examples.isFMCubeSetup_constFMCube
-- `FourierMukaiExamples/BaseChange/ResidueFields.lean`
#print axioms FourierMukai.Examples.perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity
-- `FourierMukaiExamples/BaseChange/UpperShriek.lean`
#print axioms
  FourierMukai.Examples.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity
#print axioms FourierMukai.Examples.isIso_upperTimesBeta_app_of_isProper_nonVacuity
-- `FourierMukaiExamples/CategoricalPreliminaries/CompactObject.lean`
#print axioms FourierMukai.Examples.isCompactAb_zero
-- `FourierMukaiExamples/CategoricalPreliminaries/EssentiallyDense.lean`
#print axioms FourierMukai.Examples.isEssentiallyDense_id
-- `FourierMukaiExamples/CategoricalPreliminaries/KProjectiveResolution.lean`
#print axioms FourierMukai.Examples.nonempty_kProjectiveResolution_singleFunctor
-- `FourierMukaiExamples/CategoricalPreliminaries/TwoCategory.lean`
#print axioms FourierMukai.Examples.nonempty_transadjunction_transequivalence_id_catWithTranslation
#print axioms FourierMukai.Examples.isAdjunctionInTrans_id
#print axioms FourierMukai.Examples.nonempty_transadjunction_transequivalence_id_transCat
#print axioms FourierMukai.Examples.isAdjunctionInTrans_ofId
#print axioms FourierMukai.Examples.nonempty_triangCat
#print axioms FourierMukai.Examples.nonempty_adjunction_triangCat
-- `FourierMukaiExamples/CompleteIntersection/Deviations.lean`
#print axioms FourierMukai.Examples.exists_stage_exact_of_hypersurface
#print axioms FourierMukai.Examples.card_polynomialIndices_two_of_sq_eq_bot
-- `FourierMukaiExamples/Duality/Compactification.lean`
#print axioms FourierMukai.Examples.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable
-- `FourierMukaiExamples/Duality/EtaleShriek.lean`
#print axioms FourierMukai.Examples.nonempty_upperShriek_iso_pullQc_of_isEtale_nonVacuity
-- `FourierMukaiExamples/Duality/Gorenstein.lean`
#print axioms
  FourierMukai.Examples.isGorenstein_iff_isInvertible_upperShriek_structureQcObj_nonVacuity
-- `FourierMukaiExamples/Mates/ConstantPullPush.lean`
#print axioms FourierMukai.Examples.beta_vert_comp_const
-- `FourierMukaiExamples/Mates/MateRestrict.lean`
#print axioms FourierMukai.Examples.mateEquiv_resTwoCell_top
-- `FourierMukaiExamples/Mates/TorIndependence.lean`
#print axioms FourierMukai.Examples.algebra_torIndependent_of_flat
#print axioms FourierMukai.Examples.isEtale_isSeparated_id
#print axioms FourierMukai.Examples.torIndep_of_isIso_theta_nonVacuity
#print axioms FourierMukai.Examples.nonVacuity_torIndependent_of_thetaIsoAtStructure
#print axioms FourierMukai.Examples.chartData_id
#print axioms FourierMukai.Examples.chartData_id_affine
-- `FourierMukaiExamples/Openness/Setup.lean`
#print axioms FourierMukai.Examples.fullyFaithfulOn_id
#print axioms FourierMukai.Examples.fFOrEquivOn_id
#print axioms FourierMukai.Examples.dqc_and_dbCoh_and_isRelPerfOver_of_isZero
#print axioms FourierMukai.Examples.setup_hypotheses_satisfiable
-- `FourierMukaiExamples/Perfectness/ClosedPoints.lean`
#print axioms FourierMukai.Examples.exists_dbCoh_pull_iff_forall_generalization_nonVacuity
-- `FourierMukaiExamples/Perfectness/Locus.lean`
#print axioms FourierMukai.Examples.exists_away_isPerfect_nonVacuity
#print axioms FourierMukai.Examples.range_pointsMap_subset_perfectLocus_nonVacuity
#print axioms FourierMukai.Examples.isOpen_setOf_exists_represents_perf_pull_nonVacuity
-- `FourierMukaiExamples/Perfectness/Representatives.lean`
#print axioms FourierMukai.Examples.dbqc_push_representative_nonVacuity
#print axioms FourierMukai.Examples.dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity
-- `FourierMukaiExamples/Reflexivity/InvolutionInternalHom.lean`
#print axioms FourierMukai.Examples.nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek
-- `FourierMukaiExamples/RelativelyQuasiPerfect/BoxGeneration.lean`
#print axioms FourierMukai.Examples.isCompactGeneratorQc_boxObj_nonVacuity
#print axioms FourierMukai.Examples.isCompactGeneratorQc_boxObj_of_factorization_nonVacuity
#print axioms FourierMukai.Examples.isZero_of_orthogonal_box_unit_iff_nonVacuity
-- `FourierMukaiExamples/RelativelyQuasiPerfect/Involution.lean`
#print axioms FourierMukai.Examples.isIso_bidualNu_zero
-- `FourierMukaiExamples/WeakApproximability/ElementarySquare.lean`
#print axioms FourierMukai.Examples.satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity
#print axioms
  FourierMukai.Examples.satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity
#print axioms FourierMukai.Examples.satisfiesWA_of_qcqs_nonVacuity
#print axioms FourierMukai.Examples.satisfiesStandardWA_of_qcqs_nonVacuity
-- `FourierMukaiExamples/WeakApproximability/Gluing.lean`
#print axioms FourierMukai.Examples.nonempty_gluingSetup_zeroSub
-- `FourierMukaiExamples/WeakApproximability/ModuleCategory.lean`
#print axioms FourierMukai.Examples.singlyCompactlyGenerated_singleFunctor_regularModule
-- `FourierMukaiExamples/WeakApproximability/PseudoCoherent.lean`
#print axioms FourierMukai.Examples.standardMinusC_iff_isPseudoCoherent_nonVacuity
#print axioms FourierMukai.Examples.standardMinusC_iff_of_isNoetherian_nonVacuity
-- `FourierMukaiExamples/WeakApproximability/SupportRecollement.lean`
#print axioms FourierMukai.Examples.isIso_edsAdj_unit_counit_and_tExact_nonVacuity
#print axioms FourierMukai.Examples.exists_recollement_dqcZ_of_isOpenImmersion_nonVacuity
#print axioms FourierMukai.Examples.exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity
#print axioms FourierMukai.Examples.exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity_affine
-- `FourierMukaiExamples/WeakApproximability/Vanishing.lean`
#print axioms FourierMukai.Examples.exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity
#print axioms FourierMukai.Examples.push_of_isOpenImmersion_nonVacuity
#print axioms FourierMukai.Examples.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity
-- Examples of the structures whose constructions are in the library
-- `FourierMukaiExamples/AlgebraicSpace/CountablyGenerated.lean`
#print axioms FourierMukai.Examples.isCountablyGenerated_structureSheaf
-- `FourierMukaiExamples/BaseChange/PullPushData.lean`
#print axioms FourierMukai.Examples.constTensorPullPushData
-- `FourierMukaiExamples/CategoricalPreliminaries/SerreTrace.lean`
#print axioms FourierMukai.Examples.bijective_trace_comp
#print axioms FourierMukai.Examples.isSerreTrace_homTrace
-- `FourierMukaiExamples/Mates/DoubleCategory.lean`
#print axioms FourierMukai.Examples.nonempty_doubleIso_lAdj_rAdj_cat
#print axioms FourierMukai.Examples.isAdjointTriple_const
#print axioms FourierMukai.Examples.constPullPseudofunctor
#print axioms FourierMukai.Examples.mateUnitCounitSquares_id
#print axioms FourierMukai.Examples.exists_twoCellData_isBicategory
-- `FourierMukaiExamples/Schemes/KltType.lean`
#print axioms FourierMukai.Examples.topologicalKrullDim_spec
#print axioms FourierMukai.Examples.coheight_spec_ne_one
#print axioms FourierMukai.Examples.isWeilDivisor_apply_spec
#print axioms FourierMukai.Examples.isWeilDivisor_zero_spec
#print axioms FourierMukai.Examples.exists_isDualizingComplex_spec
#print axioms FourierMukai.Examples.isRatCartier_logCanonicalDivisor_zero_spec
#print axioms FourierMukai.Examples.isKltPair_zero_spec
#print axioms FourierMukai.Examples.isCanonicalPair_zero_spec
#print axioms FourierMukai.Examples.isKltType_spec
#print axioms FourierMukai.Examples.isLogResolution_id
-- `FourierMukaiExamples/Schemes/TrivialDivisor.lean`
#print axioms FourierMukai.Examples.isDivisorEmbedding_ι_zero
-- `FourierMukaiExamples/TateResolution/GradedComplexes.lean`
#print axioms FourierMukai.Examples.isGradeDifferential_zero
#print axioms FourierMukai.Examples.isGradeChainMap_id
#print axioms FourierMukai.Examples.isShortExactPair_id_zero
#print axioms FourierMukai.Examples.isGradedComplex_zero
#print axioms FourierMukai.Examples.isGradeQuasiIso_id
#print axioms FourierMukai.Examples.isCoefficientChange_id
#print axioms FourierMukai.Examples.isStageDerivation_zero
#print axioms FourierMukai.Examples.isDualDerivation_zero
#print axioms FourierMukai.Examples.nonempty_chainEquiv_refl
-- `FourierMukaiExamples/WeakApproximability/KillingStep.lean`
#print axioms FourierMukai.Examples.nonempty_killStep_regularModule
#print axioms FourierMukai.Examples.finiteSums_biprod_regularModule
-- The powers of the maximal ideal (`FourierMukaiExamples/DirectImageLocalization/AcyclicChain.lean`)
#print axioms FourierMukai.DirectImageLocalization.isAcyclicChain_pow_maximalIdeal
