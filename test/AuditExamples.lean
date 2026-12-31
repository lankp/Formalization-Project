/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples

/-!
# Axiom audit of the examples

The `#print axioms` lines of the main results of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/`; each must report only
`propext`, `Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
-/

-- The recollement of an open subspace
-- (`FourierMukaiTheory/Examples/Recollement/OpenImmersion.lean`)
#print axioms DCAG.Examples.exists_recollement_openPointsSubspace
#print axioms DCAG.Examples.hasGluingSetupModel_openPointsSubspace
#print axioms DCAG.Examples.exists_isOpen_nonempty_compl_nonempty_specInt
#print axioms DCAG.Examples.isNoetherianSpace_specInt
-- Kernels of equivalences
-- (`FourierMukaiTheory/Examples/Kernels/Equivalence.lean`)
#print axioms DCAG.Examples.isRelPerfOver_of_isFourierMukaiKernel
#print axioms DCAG.Examples.isRelPerfOver_rightAdjointKernel_of_isFourierMukaiKernel
#print axioms DCAG.Examples.isRelPerfOver_diagKernel
-- Kernels over a base with two parts
-- (`FourierMukaiTheory/Examples/Kernels/OpenClosed.lean`)
#print axioms DCAG.Examples.dbCoh_and_isRelPerfOver_partKernel
#print axioms DCAG.Examples.FMLocus_partKernel
#print axioms
  DCAG.Examples.fullyFaithfulOn_and_not_isEquivalenceOn_transformOver_structureObj
#print axioms DCAG.Examples.exists_isNoetherianSpace_isClopen_nonempty_compl_nonempty
-- The identity functor of a projective bundle
-- (`FourierMukaiTheory/Examples/Kernels/ProjectiveBundle.lean`)
#print axioms DCAG.Examples.nonempty_transformSg_diagKernel_iso
#print axioms DCAG.Examples.equivalenceLocus_diagKernel
#print axioms DCAG.Examples.exists_dsg_projectiveBundle_not_isZero
#print axioms DCAG.Examples.isQuasiExcellentSpace_and_not_isRegular_dualNumberObject
#print axioms DCAG.Examples.exists_dsg_projectiveSpace_not_isZero
-- The cuspidal cubic
-- (`FourierMukaiTheory/Examples/Schemes/CuspidalCubic.lean`)
#print axioms DCAG.Examples.isQuasiExcellentSpace_cuspObject
#print axioms DCAG.Examples.regularLocus_cuspObject_nonempty_and_ne_univ
#print axioms DCAG.Examples.exists_specializes_mem_regularLocus_and_notMem
#print axioms DCAG.Examples.isCohenMacaulay_cuspObject
#print axioms DCAG.Examples.dimension_cuspObject_and_isEquidimensional
-- The locus of the zero kernel
-- (`FourierMukaiTheory/Examples/Kernels/ZeroKernel.lean`)
#print axioms DCAG.Examples.equivalenceLocus_id_eq_regularLocus
#print axioms DCAG.Examples.equivalenceLocus_cuspObject_nonempty_and_ne_univ
-- The dual numbers
-- (`FourierMukaiTheory/Examples/Schemes/DualNumbers.lean`)
#print axioms DCAG.Examples.isQuasiPerfect_and_isRelativelyPerfect_of_isRegularSpace
#print axioms DCAG.Examples.syntomic_specMap_dualNumber
#print axioms DCAG.Examples.not_smooth_specMap_dualNumber
#print axioms DCAG.Examples.exists_isRelativelyPerfect_and_not_perf
#print axioms DCAG.Examples.exists_isDerivedReflexive_and_not_perf
#print axioms DCAG.Examples.isDualizingComplexOnSpace_upperShriek_dualNumberHom
#print axioms DCAG.Examples.nonempty_serreFunctor_dualNumberHom
#print axioms DCAG.Examples.extensionHom_properties
-- Two points and their exchange
-- (`FourierMukaiTheory/Examples/Schemes/TwoPoints.lean`)
#print axioms DCAG.Examples.isEmpty_pull_partObj_iso
#print axioms DCAG.Examples.nontrivial_connectedComponents_twoPoints
#print axioms DCAG.Examples.pullDbCoh_properties_of_iso
#print axioms DCAG.Examples.exchange_hom_comp_overFieldHom
#print axioms DCAG.Examples.isEmpty_dbCohMap_pull_exchange_iso
-- The square of two open subspaces
-- (`FourierMukaiTheory/Examples/Recollement/DistinguishedSquare.lean`)
#print axioms DCAG.Examples.isElementaryDistinguishedSquare_of_union_eq_univ
#print axioms DCAG.Examples.exists_isOpen_union_eq_univ_specInt
-- Hypersurfaces
-- (`FourierMukaiTheory/Examples/Schemes/Hypersurfaces.lean`)
#print axioms DCAG.Examples.torIndependent_of_ker_eq_span_singleton
#print axioms DCAG.Examples.torIndependent_specMap_of_ker_eq_span_singleton
#print axioms DCAG.Examples.exists_quotientHom_eq_iff
#print axioms DCAG.Examples.isProperHom_hypersurfaceι
#print axioms DCAG.Examples.hasGlobalFiniteTorDimension_hypersurfaceι
#print axioms DCAG.Examples.not_isFlatHom_hypersurfaceι
#print axioms DCAG.Examples.torIndependent_hypersurfaceι
#print axioms DCAG.Examples.mvPolynomial_fin_two_properties
#print axioms DCAG.Examples.exists_quotientHom_eq
#print axioms DCAG.Examples.not_hasGlobalFiniteTorDimension_of_isRegularSpace
#print axioms DCAG.Examples.not_hasGlobalFiniteTorDimension_hypersurfaceι_eps
-- Projective space over a field
-- (`FourierMukaiTheory/Examples/Schemes/ProjectiveSpace.lean`)
#print axioms DCAG.Examples.not_isFinite_of_topologicalKrullDim_pos
#print axioms DCAG.Examples.topologicalKrullDim_projectiveSpaceOver
#print axioms DCAG.Examples.projectiveSpaceOver_properties
#print axioms DCAG.Examples.exists_isClosedImmersion_fromSpecResidueField
#print axioms DCAG.Examples.isClosedImmersion_closedSubschemeι
#print axioms DCAG.Examples.isFinite_closedSubschemeι_comp
#print axioms DCAG.Examples.not_isFinite_overFieldHom
#print axioms DCAG.Examples.dbCohSupported_push_closedSubschemeι
-- The direct image along an open and closed immersion of schemes
-- (`FourierMukaiTheory/Examples/Schemes/OpenClosedPushforward.lean`)
#print axioms DCAG.Examples.linear_pushforwardDbCoh
#print axioms DCAG.Examples.full_and_faithful_pushforwardDbCoh
#print axioms DCAG.Examples.derivedSupp_restrictFunctor
#print axioms DCAG.Examples.derivedSupp_skyscraperObj
#print axioms DCAG.Examples.isEquivalence_pushforwardDbCoh
#print axioms DCAG.Examples.not_isEquivalence_pushforwardDbCoh
#print axioms DCAG.Examples.isEmpty_pushforwardDbCoh_iso_id
#print axioms DCAG.Examples.isLocalCompleteIntersection_coprod
#print axioms DCAG.Examples.exists_fullyFaithful_and_not_isEquivalence
#print axioms DCAG.Examples.exists_isEquivalence_and_isEmpty_iso_id
-- Projective space over the dual numbers
-- (`FourierMukaiTheory/Examples/Schemes/ProjectiveDualNumbers.lean`)
#print axioms DCAG.Examples.isCohenMacaulay_yonedaSpace
#print axioms DCAG.Examples.isCohenMacaulay_projectiveBundleObject
#print axioms DCAG.Examples.isProperHom_projectiveSpaceObject_and_not_isRegularSpace
#print axioms DCAG.Examples.isCohenMacaulay_projectiveSpaceObject
#print axioms DCAG.Examples.topologicalKrullDim_projectiveSpaceObject_and_isEquidimensional
-- Flat base change for the identity of the base
-- (`FourierMukaiTheory/Examples/BaseChange/BaseSpace.lean`)
#print axioms DCAG.Examples.exists_isPullback_isPerfect_baseSpace
-- Flat base change for projective space
-- (`FourierMukaiTheory/Examples/BaseChange/ProjectiveSpace.lean`)
#print axioms DCAG.Examples.isIso_upperTimesBaseChange_app_projectiveSpace
#print axioms DCAG.Examples.exists_isFlat_not_isIso
-- Suprema of complexes in one degree
-- (`FourierMukaiTheory/Examples/AlgebraicSpace/PointwiseSup.lean`)
#print axioms DCAG.Examples.sup_singleFunctor_obj
#print axioms DCAG.Examples.sup_singleFunctor_field
#print axioms DCAG.Examples.supAt_singleFunctor_obj
#print axioms DCAG.Examples.supAt_structureSheaf_fieldSpace
-- The derived category of vector spaces is indecomposable
-- (`FourierMukaiTheory/Examples/OrthogonalDecomposition/VectorSpaces.lean`)
#print axioms DCAG.Examples.isIndecomposable_moduleCat_field
#print axioms DCAG.Examples.isOrthogonalDecomposition_top_and_isIndecomposable
-- Relative perfectness
-- (`FourierMukaiTheory/Examples/Kernels/RelativelyPerfect.lean`)
#print axioms DCAG.Examples.not_isRelativelyPerfect_structureDerived_hypersurfaceι_eps
#print axioms DCAG.Examples.transformOver_structureObj_hypersurfaceι_eps
#print axioms DCAG.Examples.isRelPerfOver_baseChangeKernel_diagKernel_dualNumber
-- Kernels after extensions of the base field
-- (`FourierMukaiTheory/Examples/Kernels/FieldExtension.lean`)
#print axioms DCAG.Examples.extensionTransformSg_projectiveSpaceObject
-- The arithmetic conic
-- (`FourierMukaiTheory/Examples/Kernels/ArithmeticConic.lean`)
#print axioms DCAG.Examples.ArithmeticConic.equivalenceLocus_baseChange_openPointsSubspace
#print axioms DCAG.Examples.ArithmeticConic.isRegularSpace_and_exists_not_isZero_dsg
-- Two thickenings of a point
-- (`FourierMukaiTheory/Examples/Schemes/SquareZero.lean`)
#print axioms DCAG.Examples.hasPolynomialExtGrowth_dualNumber
#print axioms DCAG.Examples.exists_not_hasPolynomialExtGrowth_doublePoint
-- The pullback to projective space
-- (`FourierMukaiTheory/Examples/Schemes/ProjectivePullback.lean`)
#print axioms DCAG.Examples.boundedCoherentPullback_projectiveSpace_dualNumber
-- One theorem more of the open and closed subspaces, and of `Spec ℤ`
#print axioms DCAG.Examples.fibreTransform_structureObj
#print axioms DCAG.Examples.exists_not_isZero_and_isWeaklyApproximable_and_isCoherent_dqcZ
-- `FourierMukaiTheory/Examples/AlgebraicSpace/Coherence.lean`
#print axioms DCAG.Examples.derivedCategoryBBounded_coh_of_isZero
#print axioms DCAG.Examples.dplusCoh_of_isZero
#print axioms DCAG.Examples.hasEtaleLocalProperty_baseSpace
#print axioms DCAG.Examples.coherence_etaleLocal_nonVacuity
-- `FourierMukaiTheory/Examples/AlgebraicSpace/InternalHom.lean`
#print axioms DCAG.Examples.DplusQc_of_isZero
#print axioms DCAG.Examples.zeroQc
#print axioms DCAG.Examples.exists_coherator_affine
#print axioms
  DCAG.Examples.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity
#print axioms DCAG.Examples.tensorSheafHomIso_nonVacuity
#print axioms DCAG.Examples.isIso_qcHomPullbackMap_coheratorAdj_of_perf_nonVacuity
#print axioms DCAG.Examples.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso_nonVacuity
#print axioms DCAG.Examples.nonVacuity_isIso_qcHomPullbackMap_of_isPseudoCoherent
-- `FourierMukaiTheory/Examples/AlgebraicSpace/OverRat.lean`
#print axioms DCAG.Examples.isOverRat_spec_rat
#print axioms DCAG.Examples.not_isOverRat_fieldSpace
#print axioms DCAG.Examples.not_isOverRat_spec_zmod

-- `FourierMukaiTheory/Examples/AlgebraicSpace/Points.lean`
#print axioms DCAG.Examples.specSpace
#print axioms DCAG.Examples.isAbsolutelyQuasiSeparated_specSpace
#print axioms DCAG.Examples.ofHom_represents_of_mem_range_nonVacuity
#print axioms DCAG.Examples.isQuasiAffineHom_of_isQuasiAffine_nonVacuity
#print axioms DCAG.Examples.isZero_pull_iff_of_point_eq_nonVacuity
-- `FourierMukaiTheory/Examples/AlgebraicSpace/Regular.lean`
#print axioms DCAG.Examples.isNoetherianSpace_yonedaSpace_of_isRegularRing
#print axioms DCAG.Examples.isRegularAt_yonedaSpace_of_isRegularRing
-- `FourierMukaiTheory/Examples/BaseChange/Properness.lean`
#print axioms DCAG.Examples.isQuasiPerfect_of_isRelativelyPerfect_nonVacuity
#print axioms DCAG.Examples.exists_isGE_iff_hom_shift_eq_zero_nonVacuity
#print axioms DCAG.Examples.exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine
-- `FourierMukaiTheory/Examples/BaseChange/RelativeDual.lean`
#print axioms DCAG.Examples.isIso_relativeDualBaseChange_nonVacuity
-- `FourierMukaiTheory/Examples/Duality/BaseChange.lean`
#print axioms DCAG.Examples.isIso_chi_and_isIso_sigma_of_perf_nonVacuity
#print axioms DCAG.Examples.baseObj
#print axioms DCAG.Examples.isIso_upperTimesBaseChange_app_nonVacuity
#print axioms DCAG.Examples.upperTimesBaseChange_open_nonVacuity
#print axioms DCAG.Examples.upperTimesBaseChange_open_perfect_nonVacuity
#print axioms DCAG.Examples.upperTimesBaseChange_isIso_nonVacuity
#print axioms DCAG.Examples.compactificationHom_nonVacuity
#print axioms DCAG.Examples.upperShriek_independence_nonVacuity
#print axioms DCAG.Examples.upperTimesBaseChange_etale_nonVacuity
#print axioms DCAG.Examples.upperTimesBaseChange_etale_perfect_nonVacuity
#print axioms DCAG.Examples.isIso_rho_app_of_dplusQc_nonVacuity
#print axioms DCAG.Examples.isIso_shriekBaseChange_app_nonVacuity
#print axioms DCAG.Examples.isIso_rho_app_of_isProper_nonVacuity
#print axioms DCAG.Examples.isIso_rho_app_of_isProper_comp_nonVacuity
#print axioms DCAG.Examples.nagata_nonVacuity
#print axioms DCAG.Examples.upperTimesBaseChange_flat_nonVacuity
-- `FourierMukaiTheory/Examples/Duality/RepresentedCoherent.lean`
#print axioms DCAG.Examples.dplusCoh_representedRightAdjoint_nonVacuity
#print axioms DCAG.Examples.exists_compactification_dplusCoh_upperShriek_nonVacuity
#print axioms DCAG.Examples.dplusCoh_upperShriek_obj_nonVacuity
-- `FourierMukaiTheory/Examples/Duality/SerreFunctor.lean`
#print axioms DCAG.Examples.nonempty_serreFunctor_id
-- `FourierMukaiTheory/Examples/EllipticFibration/GenusOneCurve.lean`
#print axioms DCAG.Examples.curveXCubedMinusX
#print axioms DCAG.Examples.isUnit_Δ_curveXCubedMinusX
#print axioms DCAG.Examples.isGenusOneCurve_curveXCubedMinusX
#print axioms DCAG.Examples.isGenusOneCurve_nonVacuity
-- `FourierMukaiTheory/Examples/EllipticFibration/IdentityMorphism.lean`
#print axioms DCAG.Examples.isEmpty_points_of_isEmpty
#print axioms DCAG.Examples.isEllipticFibration_id_of_isEmpty
#print axioms DCAG.Examples.nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity
-- `FourierMukaiTheory/Examples/EllipticFibration/PlaneCubic.lean`
#print axioms DCAG.Examples.contains_specRat
#print axioms DCAG.Examples.curveProjection
#print axioms DCAG.Examples.contains_curve
#print axioms DCAG.Examples.curveObj
#print axioms DCAG.Examples.curveHom
#print axioms DCAG.Examples.ellipticFibrationXCubedMinusX
#print axioms DCAG.Examples.ratPoint
#print axioms DCAG.Examples.ratPoint_hom
#print axioms DCAG.Examples.isEllipticFibration_ellipticFibrationXCubedMinusX
#print axioms DCAG.Examples.isEllipticFibration_nonVacuity
-- `FourierMukaiTheory/Examples/Invariance/ZeroObject.lean`
#print axioms DCAG.Examples.homBoundedBelow_of_isZero
#print axioms DCAG.Examples.homologicallyFinite_of_isZero
#print axioms DCAG.Examples.genAisle_of_isZero
#print axioms DCAG.Examples.approximable_of_mem
#print axioms DCAG.Examples.nonVacuity_isEquivalenceOn_tfae
-- `FourierMukaiTheory/Examples/Kernels/Composition.lean`
#print axioms DCAG.Examples.nonempty_transformOver_diagKernel_iso_nonVacuity
#print axioms DCAG.Examples.nonempty_transformOver_comp_iso_convolution_nonVacuity
-- `FourierMukaiTheory/Examples/Openness/FibreTransform.lean`
#print axioms DCAG.Examples.fFOrEquivOn_fibreTransform_iff_of_point_eq_nonVacuity
#print axioms DCAG.Examples.descent_dbCoh_quasiAffine_faithfullyFlat_nonVacuity
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/Openness/Locus.lean`
#print axioms DCAG.Examples.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity
#print axioms DCAG.Examples.perfectFibreLocus_of_isZero
#print axioms DCAG.Examples.nonVacuity_openPointsSubspace
-- `FourierMukaiTheory/Examples/Perfectness/Locality.lean`
#print axioms DCAG.Examples.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull
#print axioms DCAG.Examples.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull
#print axioms DCAG.Examples.nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull
-- `FourierMukaiTheory/Examples/PoincareBundle/AbelianVariety.lean`
#print axioms DCAG.Examples.isCurve_projectionOf
#print axioms DCAG.Examples.exists_isAbelianVariety_topologicalKrullDim_eq_one
-- `FourierMukaiTheory/Examples/PreferredEquivalence/Recollement.lean`
#print axioms DCAG.Examples.zeroSub_coprod_eq
#print axioms DCAG.Examples.glued_tStructure_of_recollement_nonVacuity_zero
#print axioms DCAG.Examples.glued_tStructure_of_recollement_nonVacuity_affine
#print axioms
  DCAG.Examples.isCompactObject_and_isZeroDetecting_pullZ_obj_of_factorization_nonVacuity
#print axioms DCAG.Examples.push_mem_dqc_supportedOn_nonVacuity
#print axioms DCAG.Examples.pec_of_isElementaryDistinguishedSquare_nonVacuity
-- `FourierMukaiTheory/Examples/Reflexivity/ZeroObject.lean`
#print axioms DCAG.Examples.isZero_sheafHomObj_right
#print axioms DCAG.Examples.isBoundedPseudoCoherent_of_isZero
#print axioms DCAG.Examples.isDerivedReflexive_zero
#print axioms DCAG.Examples.tfae_isDerivedReflexive_pull_hypotheses_satisfiable
#print axioms
  DCAG.Examples.isIso_reflexMap_and_isDerivedReflexive_upperShriek_hypotheses_satisfiable
#print axioms
  DCAG.Examples.dbCoh_upperShriek_structureQcObj_of_isFlatHom_hypotheses_satisfiable
#print axioms DCAG.Examples.tfae_isDerivedReflexive_nonempty_iso_pull_nonVacuity
-- `FourierMukaiTheory/Examples/RelativelyPerfect/IdentityMorphism.lean`
#print axioms DCAG.Examples.id_properties
#print axioms DCAG.Examples.nonVacuity_isRelativelyPerfect
-- `FourierMukaiTheory/Examples/RelativelyQuasiPerfect/Adjoint.lean`
#print axioms DCAG.Examples.nonVacuity_pushTensorQcHomDualizingAdjPullTensor
-- `FourierMukaiTheory/Examples/RelativelyQuasiPerfect/IdentityMorphism.lean`
#print axioms DCAG.Examples.isQcqsHom_id
#print axioms DCAG.Examples.pushQcQcHomUpperTimesIso_nonVacuity
#print axioms DCAG.Examples.isQuasiPerfect_tensorObj_and_dbqc_sheafHomObj_nonVacuity
#print axioms
  DCAG.Examples.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj_nonVacuity
-- `FourierMukaiTheory/Examples/RelativelyQuasiPerfect/Preservation.lean`
#print axioms DCAG.Examples.isZero_iff_isZero_push_tensorObj_nonVacuity
#print axioms DCAG.Examples.exists_isGE_upperShriek_obj_nonVacuity
#print axioms DCAG.Examples.isQuasiPerfect_snd_iff_perf_transformOver_obj_nonVacuity
#print axioms DCAG.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity
#print axioms
  DCAG.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity
-- `FourierMukaiTheory/Examples/RelativelyQuasiPerfect/UpperShriekPullback.lean`
#print axioms DCAG.Examples.isIso_tensorComparisonQc_of_perf_nonVacuity
#print axioms DCAG.Examples.isIso_tensorComparisonQc_structureObj_nonVacuity
-- `FourierMukaiTheory/Examples/SphericalTwist/SpanningFamily.lean`
#print axioms DCAG.Examples.exists_finset_forall_eq_sum_comp
#print axioms DCAG.Examples.evaluationDataZero
#print axioms DCAG.Examples.isEquivalence_id_of_spanning
-- `FourierMukaiTheory/Examples/TateResolution/ExteriorAlgebra.lean`
#print axioms DCAG.Examples.isRegularCycleSequence_ι_one
#print axioms DCAG.Examples.isHomologyGeneratedFrom_ι_one
#print axioms DCAG.Examples.exteriorDatum
#print axioms DCAG.Examples.exists_eq_ι_mul_add_smul
#print axioms DCAG.Examples.exteriorGenerator
#print axioms DCAG.Examples.isRegularSequence_exteriorGenerator
#print axioms DCAG.Examples.isQuasiIso_id
#print axioms DCAG.Examples.isIrredundant_cycleTowerBase_one
#print axioms DCAG.Examples.isHomologyGenerated_cycleTowerBase_one
#print axioms DCAG.Examples.exists_isAcyclicClosure_field
-- `FourierMukaiTheory/Examples/WeakApproximability/Recollement.lean`
#print axioms DCAG.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_zero
#print axioms
  DCAG.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero
#print axioms DCAG.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_affine
#print axioms
  DCAG.Examples.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero_D
#print axioms DCAG.Examples.isCompactAb_zero_D
#print axioms DCAG.Examples.exists_isCompactAb_and_isZeroDetecting_dqcZ
#print axioms DCAG.Examples.exists_isCompactAb_dqcZ_representedSpace
-- `FourierMukaiTheory/Examples/AlgebraicSpace/Conservative.lean`
#print axioms DCAG.Examples.nonVacuity_faithfullyFlat
#print axioms DCAG.Examples.nonVacuity_tfae_isZero_pull
#print axioms DCAG.Examples.nonVacuity_isQuasiAffineHom_of_comp_of_diagonal
#print axioms DCAG.Examples.nonVacuity_isZero_of_isZero_push_of_factorization
#print axioms DCAG.Examples.nonVacuity_isZero_of_isZero_push_of_isQuasiAffineHom
-- `FourierMukaiTheory/Examples/AlgebraicSpace/DerivedFibre.lean`
#print axioms DCAG.Examples.nonVacuity_supp_eq_derivedFibreSupport
#print axioms DCAG.Examples.not_isZero_extendScalars_single_self
-- `FourierMukaiTheory/Examples/AlgebraicSpace/Invertible.lean`
#print axioms DCAG.Examples.isInvertible_iff_exists_isInvertible_pull_nonVacuity
-- `FourierMukaiTheory/Examples/AlgebraicSpace/Supported.lean`
#print axioms DCAG.Examples.nonVacuity_base
#print axioms DCAG.Examples.isAffine_terminal
#print axioms DCAG.Examples.dqcZ_compactlyGenerated_nonVacuity
#print axioms DCAG.Examples.nonVacuity_detectsBelowUniformly_affine
#print axioms DCAG.Examples.nonVacuity_detectsBelowUniformly
#print axioms DCAG.Examples.nonVacuity_tStructureEquivalent_of_detectsBelowUniformly
#print axioms DCAG.Examples.quasiCoherentSupported_compactlyGenerated_nonVacuity
-- `FourierMukaiTheory/Examples/AlgebraicSpace/SupportedScheme.lean`
#print axioms DCAG.Examples.derivedQuasiCoherent_compactlyGenerated_nonVacuity
#print axioms DCAG.Examples.quasiCoherentSupportedEquivalence_generator_nonVacuity
-- `FourierMukaiTheory/Examples/BaseChange/BoundedCoherent.lean`
#print axioms DCAG.Examples.nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom
#print axioms DCAG.Examples.nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh
#print axioms DCAG.Examples.nonVacuity_dbCohSupported_push_of_isProper
#print axioms DCAG.Examples.nonVacuity_transformOver_preserves_dbCoh_of_isZero
#print axioms DCAG.Examples.nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem
#print axioms DCAG.Examples.isFlatHom_and_isSurjective_id
#print axioms DCAG.Examples.nonVacuity_isRelPerfOver_of_baseChangeKernel
#print axioms DCAG.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/BaseChange/Cube.lean`
#print axioms DCAG.Examples.isIso_beta_app_of_isFlat_nonVacuity
#print axioms DCAG.Examples.isFMCubeSetup_constFMCube
-- `FourierMukaiTheory/Examples/BaseChange/ResidueFields.lean`
#print axioms DCAG.Examples.perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity
-- `FourierMukaiTheory/Examples/BaseChange/UpperShriek.lean`
#print axioms
  DCAG.Examples.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_nonVacuity
#print axioms DCAG.Examples.isIso_upperTimesBeta_app_of_isProper_nonVacuity
-- `FourierMukaiTheory/Examples/CategoricalPreliminaries/CompactObject.lean`
#print axioms DCAG.Examples.isCompactAb_zero
-- `FourierMukaiTheory/Examples/CategoricalPreliminaries/EssentiallyDense.lean`
#print axioms DCAG.Examples.isEssentiallyDense_id
-- `FourierMukaiTheory/Examples/CategoricalPreliminaries/KProjectiveResolution.lean`
#print axioms DCAG.Examples.nonempty_kProjectiveResolution_singleFunctor
-- `FourierMukaiTheory/Examples/CategoricalPreliminaries/TwoCategory.lean`
#print axioms DCAG.Examples.nonempty_transadjunction_transequivalence_id_catWithTranslation
#print axioms DCAG.Examples.isAdjunctionInTrans_id
#print axioms DCAG.Examples.nonempty_transadjunction_transequivalence_id_transCat
#print axioms DCAG.Examples.isAdjunctionInTrans_ofId
#print axioms DCAG.Examples.nonempty_triangCat
#print axioms DCAG.Examples.nonempty_adjunction_triangCat
-- `FourierMukaiTheory/Examples/CompleteIntersection/Deviations.lean`
#print axioms DCAG.Examples.exists_stage_exact_of_hypersurface
#print axioms DCAG.Examples.card_polynomialIndices_two_of_sq_eq_bot
-- `FourierMukaiTheory/Examples/Duality/Compactification.lean`
#print axioms DCAG.Examples.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable
-- `FourierMukaiTheory/Examples/Duality/EtaleShriek.lean`
#print axioms DCAG.Examples.nonempty_upperShriek_iso_pullQc_of_isEtale_nonVacuity
-- `FourierMukaiTheory/Examples/Duality/Gorenstein.lean`
#print axioms
  DCAG.Examples.isGorenstein_iff_isInvertible_upperShriek_structureQcObj_nonVacuity
-- `FourierMukaiTheory/Examples/Mates/ConstantPullPush.lean`
#print axioms DCAG.Examples.beta_vert_comp_const
-- `FourierMukaiTheory/Examples/Mates/MateRestrict.lean`
#print axioms DCAG.Examples.mateEquiv_resTwoCell_top
-- `FourierMukaiTheory/Examples/Mates/TorIndependence.lean`
#print axioms DCAG.Examples.algebra_torIndependent_of_flat
#print axioms DCAG.Examples.isEtale_isSeparated_id
#print axioms DCAG.Examples.torIndep_of_isIso_theta_nonVacuity
#print axioms DCAG.Examples.nonVacuity_torIndependent_of_thetaIsoAtStructure
#print axioms DCAG.Examples.chartData_id
#print axioms DCAG.Examples.chartData_id_affine
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/Openness/Setup.lean`
#print axioms DCAG.Examples.fullyFaithfulOn_id
#print axioms DCAG.Examples.fFOrEquivOn_id
#print axioms DCAG.Examples.dqc_and_dbCoh_and_isRelPerfOver_of_isZero
#print axioms DCAG.Examples.setup_hypotheses_satisfiable
-- `FourierMukaiTheory/Examples/Perfectness/ClosedPoints.lean`
#print axioms DCAG.Examples.exists_dbCoh_pull_iff_forall_generalization_nonVacuity
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/Perfectness/Locus.lean`
#print axioms DCAG.Examples.exists_away_isPerfect_nonVacuity
#print axioms DCAG.Examples.range_pointsMap_subset_perfectLocus_nonVacuity
#print axioms DCAG.Examples.isOpen_setOf_exists_represents_perf_pull_nonVacuity
-- `FourierMukaiTheory/Examples/Perfectness/Representatives.lean`
#print axioms DCAG.Examples.dbqc_push_representative_nonVacuity
#print axioms DCAG.Examples.dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity
-- `FourierMukaiTheory/Examples/Reflexivity/InvolutionInternalHom.lean`
#print axioms DCAG.Examples.nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek
-- `FourierMukaiTheory/Examples/RelativelyQuasiPerfect/BoxGeneration.lean`
#print axioms DCAG.Examples.isCompactGeneratorQc_boxObj_nonVacuity
#print axioms DCAG.Examples.isCompactGeneratorQc_boxObj_of_factorization_nonVacuity
#print axioms DCAG.Examples.isZero_of_orthogonal_box_unit_iff_nonVacuity
-- `FourierMukaiTheory/Examples/RelativelyQuasiPerfect/Involution.lean`
#print axioms DCAG.Examples.isIso_bidualNu_zero
-- `FourierMukaiTheory/Examples/WeakApproximability/ElementarySquare.lean`
#print axioms DCAG.Examples.satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity
#print axioms
  DCAG.Examples.satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity
#print axioms DCAG.Examples.satisfiesWA_of_qcqs_nonVacuity
#print axioms DCAG.Examples.satisfiesStandardWA_of_qcqs_nonVacuity
-- `FourierMukaiTheory/Examples/WeakApproximability/Gluing.lean`
#print axioms DCAG.Examples.nonempty_gluingSetup_zeroSub
-- `FourierMukaiTheory/Examples/WeakApproximability/ModuleCategory.lean`
#print axioms DCAG.Examples.singlyCompactlyGenerated_singleFunctor_regularModule
-- `FourierMukaiTheory/Examples/WeakApproximability/PseudoCoherent.lean`
#print axioms DCAG.Examples.standardMinusC_iff_isPseudoCoherent_nonVacuity
#print axioms DCAG.Examples.standardMinusC_iff_of_isNoetherian_nonVacuity
-- `FourierMukaiTheory/Examples/WeakApproximability/SupportRecollement.lean`
#print axioms DCAG.Examples.isIso_edsAdj_unit_counit_and_tExact_nonVacuity
#print axioms DCAG.Examples.exists_recollement_dqcZ_of_isOpenImmersion_nonVacuity
#print axioms DCAG.Examples.exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity
#print axioms DCAG.Examples.exists_hom_shift_eq_zero_of_recollement_dqcZ_nonVacuity_affine
-- `FourierMukaiTheory/Examples/WeakApproximability/Vanishing.lean`
#print axioms DCAG.Examples.exists_hom_obj_shift_eq_zero_of_isCompactObject_nonVacuity
#print axioms DCAG.Examples.push_of_isOpenImmersion_nonVacuity
#print axioms DCAG.Examples.exists_hom_obj_shift_eq_zero_of_isCompactObject_dqcZ_nonVacuity
-- Examples of the structures whose constructions are in the library
-- `FourierMukaiTheory/Examples/AlgebraicSpace/CountablyGenerated.lean`
#print axioms DCAG.Examples.isCountablyGenerated_structureSheaf
-- `FourierMukaiTheory/Examples/BaseChange/PullPushData.lean`
#print axioms DCAG.Examples.constTensorPullPushData
-- `FourierMukaiTheory/Examples/CategoricalPreliminaries/SerreTrace.lean`
#print axioms DCAG.Examples.bijective_trace_comp
#print axioms DCAG.Examples.isSerreTrace_homTrace
-- `FourierMukaiTheory/Examples/Mates/DoubleCategory.lean`
#print axioms DCAG.Examples.nonempty_doubleIso_lAdj_rAdj_cat
#print axioms DCAG.Examples.isAdjointTriple_const
#print axioms DCAG.Examples.constPullPseudofunctor
#print axioms DCAG.Examples.mateUnitCounitSquares_id
#print axioms DCAG.Examples.exists_twoCellData_isBicategory
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/Schemes/KltType.lean`
#print axioms DCAG.Examples.topologicalKrullDim_spec
#print axioms DCAG.Examples.coheight_spec_ne_one
#print axioms DCAG.Examples.isWeilDivisor_apply_spec
#print axioms DCAG.Examples.isWeilDivisor_zero_spec
#print axioms DCAG.Examples.exists_isDualizingComplex_spec
#print axioms DCAG.Examples.isRatCartier_logCanonicalDivisor_zero_spec
#print axioms DCAG.Examples.isKltPair_zero_spec
#print axioms DCAG.Examples.isCanonicalPair_zero_spec
#print axioms DCAG.Examples.isKltType_spec
#print axioms DCAG.Examples.isLogResolution_id
-- `FourierMukaiTheory/Examples/Schemes/TrivialDivisor.lean`
#print axioms DCAG.Examples.isDivisorEmbedding_ι_zero
-- `FourierMukaiTheory/Examples/TateResolution/GradedComplexes.lean`
#print axioms DCAG.Examples.isGradeDifferential_zero
#print axioms DCAG.Examples.isGradeChainMap_id
#print axioms DCAG.Examples.isShortExactPair_id_zero
#print axioms DCAG.Examples.isGradedComplex_zero
#print axioms DCAG.Examples.isGradeQuasiIso_id
#print axioms DCAG.Examples.isCoefficientChange_id
#print axioms DCAG.Examples.isStageDerivation_zero
#print axioms DCAG.Examples.isDualDerivation_zero
#print axioms DCAG.Examples.nonempty_chainEquiv_refl
-- `FourierMukaiTheory/Examples/WeakApproximability/KillingStep.lean`
#print axioms DCAG.Examples.nonempty_killStep_regularModule
#print axioms DCAG.Examples.finiteSums_biprod_regularModule
-- The powers of the maximal ideal
-- (`FourierMukaiTheory/Examples/DirectImageLocalization/AcyclicChain.lean`)
#print axioms DCAG.DirectImageLocalization.isAcyclicChain_pow_maximalIdeal
-- The conductor criterion: discrete valuation rings
-- (`FourierMukaiTheory/Examples/Duality/ConductorCriterion.lean`)
#print axioms DCAG.Examples.range_evalOne_eq_span_nonVacuity
-- The affine line as a toric variety
-- (`FourierMukaiTheory/Examples/Toric/AffineLine.lean`)
#print axioms DCAG.Toric.isOpenImmersion_affineLine
#print axioms DCAG.Toric.isToricVariety_affineLine
-- A torus as a toric variety
-- (`FourierMukaiTheory/Examples/Toric/Torus.lean`)
#print axioms DCAG.Toric.isSplitTorus_splitTorus
#print axioms DCAG.Toric.isToricVariety_id
