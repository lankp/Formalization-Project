/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the kernels of partners over a field

The `#print axioms` lines of the declarations on kernels over a field, families of points and
determinantal partners; each must report only `propext`, `Classical.choice` and `Quot.sound`. It
needs the full build.
-/

-- Noetherian base change of relative perfectness for arbitrary fibre products
#print axioms DCAG.BaseChange.isRelativelyPerfect_pull_of_isPullback_of_isNoetherianSpace
-- The two surfaces outside one point of the projective space
#print axioms DCAG.DeterminantalPartners.IsCubicOverComplement
#print axioms DCAG.DeterminantalPartners.IsCubicOverComplement.isIrreducible
#print axioms DCAG.DeterminantalPartners.IsCubicOverComplement.isRegularLocalRing
#print axioms DCAG.DeterminantalPartners.chartCoordinate
#print axioms DCAG.DeterminantalPartners.chartCoordinate_self
#print axioms DCAG.DeterminantalPartners.coordinateOpen_le_fittingGeneratorOpen_transpose
#print axioms DCAG.DeterminantalPartners.cubicOpen
#print axioms DCAG.DeterminantalPartners.det_evalMatrix_chartCoordinate
#print axioms DCAG.DeterminantalPartners.isCubicOverComplement_first
#print axioms DCAG.DeterminantalPartners.isCubicOverComplement_second
#print axioms DCAG.DeterminantalPartners.isUniversalPoint_chartCoordinate
#print axioms DCAG.DeterminantalPartners.minorIdeal_one_chartCoordinate
#print axioms DCAG.DeterminantalPartners.minorIdeal_one_evalMatrix_partnerMatrix
-- The cubic surface of the determinantal partners
#print axioms DCAG.DeterminantalPartners.X_mem_of_pderiv_cubic_mem
#print axioms DCAG.DeterminantalPartners.cubic
#print axioms DCAG.DeterminantalPartners.cubicChart
#print axioms DCAG.DeterminantalPartners.cubicChart_one
#print axioms DCAG.DeterminantalPartners.cubicChart_two
#print axioms DCAG.DeterminantalPartners.cubicChart_zero
#print axioms DCAG.DeterminantalPartners.cubic_ne_zero
#print axioms DCAG.DeterminantalPartners.isHomogeneous_cubic
#print axioms DCAG.DeterminantalPartners.isRegularLocalRing_cubicChart
#print axioms DCAG.DeterminantalPartners.mem_and_mem_of_mem
#print axioms DCAG.DeterminantalPartners.mem_of_natCast_mul_mem
#print axioms DCAG.DeterminantalPartners.prime_cubic
#print axioms DCAG.DeterminantalPartners.prime_cubicChart
#print axioms DCAG.DeterminantalPartners.ringKrullDim_cubicChart
#print axioms MvPolynomial.IsHomogeneous.constantCoeff_eq_zero_of_mul
#print axioms MvPolynomial.prime_rename_of_injective
-- A point of the determinantal partners outside the coordinate planes
#print axioms DCAG.DeterminantalPartners.exists_forall_mem_coordinateOpen
#print axioms DCAG.DeterminantalPartners.exists_forall_mem_coordinateOpen_transpose
-- The two surfaces are integral local complete intersections
#print axioms DCAG.DeterminantalPartners.IsCubicOverComplement.isIntegral
#print axioms DCAG.DeterminantalPartners.exists_isOpenImmersion_bundleChart_of_isUniversalSolution
#print axioms DCAG.DeterminantalPartners.exists_isOpenImmersion_nonNormalChart
#print axioms DCAG.DeterminantalPartners.exists_isOpenImmersion_regularChart
#print axioms DCAG.DeterminantalPartners.exists_isOpenImmersion_singularChart
#print axioms DCAG.DeterminantalPartners.exists_isOpenImmersion_transposeChart
#print axioms DCAG.DeterminantalPartners.isIntegral_first
#print axioms DCAG.DeterminantalPartners.isIntegral_second
-- The kernel of the determinantal partners
#print axioms DCAG.DeterminantalPartners.derivedSupp_partnerKernel
#print axioms DCAG.DeterminantalPartners.exists_finite_derivedSupp_partnerKernel_inter
#print axioms DCAG.DeterminantalPartners.fibreProductInclusion
#print axioms DCAG.DeterminantalPartners.firstMorphism
#print axioms DCAG.DeterminantalPartners.firstSurface
#print axioms DCAG.DeterminantalPartners.isEquivalenceOn_pull_push_fibreProductInclusion
#print axioms DCAG.DeterminantalPartners.isPartnerKernel_partnerKernel
#print axioms DCAG.DeterminantalPartners.isPullback_fibreProductInclusion
#print axioms DCAG.DeterminantalPartners.partnerKernel
#print axioms DCAG.DeterminantalPartners.secondMorphism
#print axioms DCAG.DeterminantalPartners.secondSurface
-- The first surface is normal and the second is not
#print axioms DCAG.DeterminantalPartners.isIntegrallyClosed_stalk_first
#print axioms DCAG.DeterminantalPartners.not_forall_isIntegrallyClosed_stalk_second
-- The matrix of the determinantal partners
#print axioms DCAG.DeterminantalPartners.CoordinateIndex
#print axioms DCAG.DeterminantalPartners.coordinateProduct
#print axioms DCAG.DeterminantalPartners.evalMatrix_partnerMatrix
#print axioms DCAG.DeterminantalPartners.forall_coordinateIndex
#print axioms DCAG.DeterminantalPartners.hasCoordinateMatrix_partnerMorphism
#print axioms DCAG.DeterminantalPartners.partnerMatrix
#print axioms DCAG.DeterminantalPartners.partnerMatrix_relations_iff
#print axioms DCAG.DeterminantalPartners.partnerMatrix_transpose_relations_iff
#print axioms DCAG.DeterminantalPartners.partnerMorphism
#print axioms DCAG.DeterminantalPartners.projectiveThreeSpace
#print axioms DCAG.DeterminantalPartners.twistOne
#print axioms DCAG.DeterminantalPartners.twistTwo
-- Charts of a normal and of a non-normal surface
#print axioms DCAG.DeterminantalPartners.exists_height_eq_one_and_not_isRegularLocalRing
#print axioms DCAG.DeterminantalPartners.isLocalCompleteIntersection_quotient
#print axioms DCAG.DeterminantalPartners.isRegularLocalRing_of_X_three_notMem
#print axioms DCAG.DeterminantalPartners.nonNormalChartEquation
#print axioms DCAG.DeterminantalPartners.not_isNormalRing_quotient
#print axioms DCAG.DeterminantalPartners.singularChartEquation
-- The determinantal partners
#print axioms DCAG.DeterminantalPartners.exists_forall_mem_coordinateOpen_firstModule
#print axioms DCAG.DeterminantalPartners.exists_forall_mem_coordinateOpen_secondModule
#print axioms DCAG.DeterminantalPartners.firstModule
#print axioms DCAG.DeterminantalPartners.hasCoordinateMatrix_dualMap_partnerMorphism
#print axioms DCAG.DeterminantalPartners.isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo
#print axioms DCAG.DeterminantalPartners.isHProjective_structureMorphism
#print axioms DCAG.DeterminantalPartners.isIntegral_and_isLocalCompleteIntersectionOver_first
#print axioms DCAG.DeterminantalPartners.isIntegral_and_isLocalCompleteIntersectionOver_second
#print axioms DCAG.DeterminantalPartners.isNormal_first
#print axioms DCAG.DeterminantalPartners.not_isNormal_second
#print axioms DCAG.DeterminantalPartners.secondModule
#print axioms DCAG.DeterminantalPartners.structureMorphism
-- The charts of the determinantal partners at the vertex
#print axioms DCAG.DeterminantalPartners.coordinateVector
#print axioms DCAG.DeterminantalPartners.isUniversalSolution_nonNormalChart
#print axioms DCAG.DeterminantalPartners.isUniversalSolution_regularChart
#print axioms DCAG.DeterminantalPartners.isUniversalSolution_singularChart
#print axioms DCAG.DeterminantalPartners.isUniversalSolution_transposeChart
#print axioms DCAG.DeterminantalPartners.regularChartEquation
#print axioms DCAG.DeterminantalPartners.transposeChartEquation
-- Actions given by families of autoequivalences
#print axioms DCAG.FieldKernels.SendsPoint
#print axioms DCAG.FieldKernels.SendsPoint.mul
#print axioms DCAG.FieldKernels.exists_hom_forall_iso
#print axioms DCAG.FieldKernels.exists_hom_forall_iso_shift
#print axioms DCAG.FieldKernels.exists_iso_shift_iff_finite
#print axioms DCAG.FieldKernels.exists_modObj_of_family
#print axioms DCAG.FieldKernels.fibreInclusion_imagePoint
#print axioms DCAG.FieldKernels.finite_derivedSupp_pullback_iff
#print axioms DCAG.FieldKernels.imagePoint_one_mem
#print axioms DCAG.FieldKernels.sendsPoint
#print axioms DCAG.FieldKernels.sendsPoint_iff
-- The adjoint kernels of a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_of_swapKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_leftKernel
#print axioms
    DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_leftKernel_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_rightKernel
#print axioms
    DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.swapKernel_leftKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.swapKernel_rightKernel
#print axioms DCAG.FieldKernels.isNoetherian_of_isProper
#print axioms DCAG.FieldKernels.isRelativelyPerfectOver_of_iso_derivedPullback
#print axioms DCAG.FieldKernels.quasiCoherentFourierMukaiSwapKernelIso
-- Fourier–Mukai partners and extensions of the field
#print axioms DCAG.FieldKernels.isPartnerKernel_baseChange
-- Kernels of Fourier–Mukai partners: basic properties
#print axioms DCAG.FieldKernels.IsPartnerKernel.isQCohAll
#print axioms DCAG.FieldKernels.derivedQuasiCoherent_leftKernel
#print axioms DCAG.FieldKernels.derivedQuasiCoherent_rightKernel
#print axioms DCAG.FieldKernels.fourierMukaiSwapKernelIso
#print axioms DCAG.FieldKernels.isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai
#print axioms DCAG.FieldKernels.isPartnerKernel_iff
#print axioms DCAG.FieldKernels.isPullback_productBaseChangeProj
#print axioms DCAG.FieldKernels.isPullback_productBaseChangeProj_fst
#print axioms DCAG.FieldKernels.leftKernelRepresentableBy
#print axioms DCAG.FieldKernels.leftKernel_eq
#print axioms DCAG.FieldKernels.productBaseChangeProj_fst
#print axioms DCAG.FieldKernels.productBaseChangeProj_fst_assoc
#print axioms DCAG.FieldKernels.productBaseChangeProj_snd
#print axioms DCAG.FieldKernels.productBaseChangeProj_snd_assoc
#print axioms DCAG.FieldKernels.rightKernelRepresentableBy
#print axioms DCAG.FieldKernels.rightKernel_eq
#print axioms DCAG.FieldKernels.spanPullbackIso
#print axioms DCAG.FieldKernels.swapKernel_eq
-- Convolution of kernels over a field
#print axioms DCAG.FieldKernels.convolutionAssoc
#print axioms DCAG.FieldKernels.convolutionDiagonal
#print axioms DCAG.FieldKernels.diagonalConvolution
#print axioms DCAG.FieldKernels.fourierMukaiComp
#print axioms DCAG.FieldKernels.fourierMukaiDiagonal
-- Points on which every curve has nonzero degree
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_of_forall_degree_ne_zero
#print axioms DCAG.FieldKernels.IsPartnerKernel.preimage_fibreInclusionSnd_eq_singleton
-- Kernels of Fourier–Mukai partners
#print axioms DCAG.FieldKernels.IsPartnerKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_boundedCoherentDerived
#print axioms DCAG.FieldKernels.fieldExtensionMap
#print axioms DCAG.FieldKernels.inDegreeZero
#print axioms DCAG.FieldKernels.leftKernel
#print axioms DCAG.FieldKernels.productBaseChangeProj
#print axioms DCAG.FieldKernels.rightKernel
#print axioms DCAG.FieldKernels.swapKernel
-- The degree of the dualizing sheaf on the fibres of the support
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_isInvertible_homology_tensor_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_mem_supp_homology_pullback_fibre
#print axioms DCAG.FieldKernels.IsPartnerKernel.fst_snd_fibreInclusionSnd_apply
#print axioms DCAG.FieldKernels.IsPartnerKernel.invertibleCurveDegree_dualizingSheaf_eq_zero
#print axioms DCAG.FieldKernels.IsPartnerKernel.isCoherent_homology_pullback_fibre
#print axioms DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_stalk_of_mem_fibre
#print axioms DCAG.FieldKernels.IsPartnerKernel.isPseudoCoherent_fibre
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_dualizingTwist_fibre_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.range_subset_range_fieldGorensteinLocus_ι
#print axioms DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_natDim_fst
#print axioms DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_fibre
#print axioms DCAG.FieldKernels.exists_isInvertible_dualizingSheaf_iso_of_isGorenstein
-- The diagonal is the kernel of an equivalence
#print axioms DCAG.FieldKernels.isPartnerKernel_diagonal
-- Comparison of dualizing sheaves along discrete valuation rings
#print axioms DCAG.FieldKernels.Spec_map_genericGraphResidue_fromSpecStalk
#print axioms DCAG.FieldKernels.genericGraphResidue
#print axioms DCAG.FieldKernels.genericGraphResidue_stalkMap_fst
#print axioms DCAG.FieldKernels.genericGraphResidue_stalkMap_snd
#print axioms DCAG.FieldKernels.graphMap_specializes
#print axioms DCAG.FieldKernels.instIsLocalHomGenericGraphResidue
#print axioms DCAG.FieldKernels.span_image_stalkImage_eq
-- The locus of points is stable, and its isomorphism is equivariant
#print axioms DCAG.FieldKernels.exists_comp_overOpenι_eq
#print axioms DCAG.FieldKernels.exists_imagePoint_mem_fst
#print axioms DCAG.FieldKernels.exists_imagePoint_mem_snd
#print axioms DCAG.FieldKernels.exists_modObj_forall_iso
#print axioms DCAG.FieldKernels.imagePoint_translate_mem_fst
#print axioms DCAG.FieldKernels.isModHom_of_forall_iso
#print axioms DCAG.FieldKernels.isStable_pointLocusFst
#print axioms DCAG.FieldKernels.isStable_pointLocusSnd
-- Families of shifted points
#print axioms DCAG.FieldKernels.boundedCoherentDerived_derivedPullback_of_isOpenImmersion
#print axioms DCAG.FieldKernels.derivedSupp_inter_preimage_fst
#print axioms DCAG.FieldKernels.derivedSupp_inter_preimage_fst_of_iso
#print axioms DCAG.FieldKernels.exists_iso_pushforward_graph
#print axioms DCAG.FieldKernels.exists_iso_pushforward_graph_of_const
#print axioms DCAG.FieldKernels.exists_iso_pushforward_graph_of_isOpenImmersion
#print axioms DCAG.FieldKernels.exists_locallyConstant_homology
#print axioms DCAG.FieldKernels.exists_single_iso_pushforward_graph
#print axioms DCAG.FieldKernels.fibreInclusion_comp_baseChangeInclusion
#print axioms DCAG.FieldKernels.fibrePushforwardIso
#print axioms DCAG.FieldKernels.fibreRestrictionIso
#print axioms DCAG.FieldKernels.isClosed_singleton_of_isOpenImmersion
#print axioms DCAG.FieldKernels.isFinite_annihilatorIdeal_cohomologySum
#print axioms DCAG.FieldKernels.isPullback_fibreInclusion
#print axioms DCAG.FieldKernels.isPullback_graph
#print axioms DCAG.FieldKernels.isZero_homology_and_isInvertible_pushforward_of_const
#print axioms DCAG.FieldKernels.nonempty_fibre_iso_single
#print axioms DCAG.FieldKernels.nonempty_iso_derivedPushforward_shift
#print axioms DCAG.FieldKernels.pullbackPushforwardGraphIso
#print axioms DCAG.FieldKernels.pushforwardSkyscraperIso
#print axioms DCAG.FieldKernels.range_baseChangeInclusion
-- The comparison of the dualizing sheaves of partners at the generic point
#print axioms DCAG.FieldKernels.Spec_map_functionFieldMap_fromSpecStalk
#print axioms DCAG.FieldKernels.eq_genericGraphPoint_iff
#print axioms DCAG.FieldKernels.existsUnique_isInducedStalkEquiv_dualizingSheaf
#print axioms DCAG.FieldKernels.functionFieldMap_functionFieldEquiv
#print axioms DCAG.FieldKernels.genericGraphPoint_apply
#print axioms DCAG.FieldKernels.genericGraphPoint_fst
#print axioms DCAG.FieldKernels.genericGraphPoint_fst_assoc
#print axioms DCAG.FieldKernels.genericGraphPoint_snd
#print axioms DCAG.FieldKernels.genericGraphPoint_snd_assoc
#print axioms DCAG.FieldKernels.graphStalkEquivSnd_symm_graphStalkEquivFst
-- The isomorphism of stalks which an isomorphism of twists induces
#print axioms DCAG.FieldKernels.IsInducedStalkEquiv
#print axioms DCAG.FieldKernels.IsInducedStalkEquiv.map_smul
#print axioms DCAG.FieldKernels.IsInducedStalkEquiv.map_stalkProduct
-- Gorenstein points on the support of the kernel of an equivalence
#print axioms DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_iff_of_mem_derivedSupp
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_derivedStalk_iso_shift_iff
#print axioms DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_derivedSupp
-- Descent of graphs along an extension of the base field
#print axioms DCAG.FieldKernels.exists_iso_pushforward_graph_of_baseChange
-- Kernels supported on the graph of an open immersion
#print axioms DCAG.FieldKernels.bijective_residue_comp_stalkMap_fst
#print axioms DCAG.FieldKernels.bijective_residue_comp_stalkMap_snd
#print axioms DCAG.FieldKernels.existsUnique_addEquiv_graphMap
#print axioms DCAG.FieldKernels.graphStalkEquivFst_apply
#print axioms DCAG.FieldKernels.graphStalkEquivSnd_apply
#print axioms DCAG.FieldKernels.isZero_homology_derivedStalk_graphMap
#print axioms DCAG.FieldKernels.ker_stalkMap_graphMap
#print axioms DCAG.FieldKernels.nonempty_derivedStalk_graphMap_iso
#print axioms DCAG.FieldKernels.nonempty_derivedStalk_graphMap_iso_residueField
#print axioms DCAG.FieldKernels.nonempty_homology_derivedStalk_graphMap_linearEquiv
#print axioms DCAG.FieldKernels.residue_stalkMap_snd_eq
#print axioms DCAG.FieldKernels.smul_homology_derivedStalk_graphMap_eq_zero
#print axioms DCAG.FieldKernels.surjective_stalkMap_graphMap
-- The kernel of the identity functor
#print axioms DCAG.FieldKernels.derivedSupp_inter_preimage_snd_subset
#print axioms DCAG.FieldKernels.exists_section_iso_of_pushforward_snd
#print axioms DCAG.FieldKernels.fst_section_eq
#print axioms DCAG.FieldKernels.isFinite_annihilatorIdeal_cohomologySum_snd
#print axioms DCAG.FieldKernels.isZero_homology_and_nonempty_pushforward_snd_homology_iso
#print axioms DCAG.FieldKernels.nonempty_iso_diagonal_of_iso_id
#print axioms DCAG.FieldKernels.nonempty_natIso_pullback_of_derivedPullback
#print axioms DCAG.FieldKernels.snd_eq_of_mem_derivedSupp
-- The action of a group on a Fourier–Mukai partner
#print axioms DCAG.FieldKernels.exists_modObj_translationTransform
#print axioms DCAG.FieldKernels.instCommShiftTranslationTransform
#print axioms DCAG.FieldKernels.nonempty_fourierMukai_comp_iso
#print axioms DCAG.FieldKernels.nonempty_fourierMukai_translate_iso
#print axioms DCAG.FieldKernels.preservesZeroMorphisms_translationTransform
-- The inverse kernel of a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.IsPartnerKernel.convolution
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_convolution_iso_diagonal
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_convolution_rightKernel_iso_diagonal
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_of_iso_on_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_leftKernel_iso_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_rightKernel_convolution_iso_diagonal
#print axioms DCAG.FieldKernels.IsPartnerKernel.of_iso_on_boundedCoherentDerived
#print axioms DCAG.FieldKernels.fourierMukaiConvolutionCompIso
-- The kernel of a Fourier–Mukai equivalence and the dualizing complexes
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_fst
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_snd
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_fst
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_snd
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingComplex_iso
#print axioms DCAG.FieldKernels.boundedCoherentDerived_tensor
#print axioms DCAG.FieldKernels.isPseudoCoherent_dualizingComplex
-- The fibres of the support of the kernel of a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_fourierMukai_skyscraperObj
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel_fourierMukai_skyscraperObj
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_swapKernel_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusion
#print axioms DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusionSnd
#print axioms DCAG.FieldKernels.fibreInclusionSnd_fst
#print axioms DCAG.FieldKernels.fibreInclusionSnd_fst_assoc
#print axioms DCAG.FieldKernels.fibreInclusionSnd_snd
#print axioms DCAG.FieldKernels.fibreInclusionSnd_snd_assoc
#print axioms DCAG.FieldKernels.isClosedImmersion_fibreInclusion
#print axioms DCAG.FieldKernels.isClosedImmersion_fibreInclusionSnd
#print axioms DCAG.FieldKernels.preimageFibreInclusionHomeomorph
#print axioms DCAG.FieldKernels.preimageFibreInclusionSndHomeomorph
#print axioms DCAG.FieldKernels.range_fibreInclusion
#print axioms DCAG.FieldKernels.range_fibreInclusionSnd
#print axioms DCAG.FieldKernels.swapKernelTransformSkyscraperIso
-- The support of the kernel of a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.eq_zero_of_hom_fourierMukai_skyscraperObj_shift
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_fst_eq
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_snd_eq
#print axioms DCAG.FieldKernels.IsPartnerKernel.isField_end_fourierMukai_skyscraperObj
#print axioms DCAG.FieldKernels.IsPartnerKernel.map_bijective
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_relativeDual_rightKernel_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.not_isZero_fourierMukai_skyscraperObj
#print axioms DCAG.IntegralTransform.derivedSupp_relativeDual_subset
-- Partners of normal varieties with pseudo-rational singularities
#print axioms DCAG.FieldKernels.isNormal_of_isPartnerKernel
-- A normal surface with a partner that is not normal
#print axioms DCAG.FieldKernels.exists_isPartnerKernel_isNormal_not_isNormal
-- Fourier–Mukai partners of normal complete intersections
#print axioms AlgebraicGeometry.Scheme.IsLocalCompleteIntersectionOver.isCohenMacaulay
#print axioms DCAG.FieldKernels.exists_isPartnerKernel_not_hasPseudoRationalSingularities
-- The dualizing sheaves of partners at the generic point of a graph
#print axioms DCAG.FieldKernels.IsPartnerKernel.areFourierMukaiPartners
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_dualizingSheaf
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingSheaf
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_dualizingSheaf_shift
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingSheaf_iso
#print axioms DCAG.FieldKernels.bijective_tensorStalkProduct_dualizingSheaf
#print axioms DCAG.FieldKernels.closure_range_mem_irreducibleComponents
#print axioms DCAG.FieldKernels.closure_singleton_genericPoint
#print axioms DCAG.FieldKernels.existsUnique_addEquiv_stalk_dualizingSheaf
#print axioms DCAG.FieldKernels.graph_genericPoint
#print axioms DCAG.FieldKernels.isZero_homology_stalk_tensor_dualizingSheaf
#print axioms DCAG.FieldKernels.nonempty_derivedStalk_genericPoint_iso
#print axioms DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_fst
#print axioms DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_snd
-- The torus of a toric variety with a Fourier–Mukai partner
#print axioms DCAG.Toric.opensRange_le_pointLocusFst
-- Fourier–Mukai partners over a field
#print axioms DCAG.FieldKernels.areFourierMukaiPartners_iff_exists_isPartnerKernel
-- The locus where a Fourier–Mukai equivalence maps points to points
#print axioms DCAG.FieldKernels.IsPartnerKernel.finite_derivedSupp_swapKernel_rightKernel_inter_iff
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_iff
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd_iff
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusFst_swapKernel_rightKernel
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd_swapKernel_rightKernel
-- The locus where a Fourier–Mukai equivalence maps points to points
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusFst
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd
-- The loci of finite fibres and extensions of the base field
#print axioms DCAG.FieldKernels.IsPartnerKernel.baseChange
#print axioms DCAG.FieldKernels.IsPartnerKernel.derivedSupp_baseChange
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusFst_baseChange
#print axioms DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd_baseChange
#print axioms DCAG.FieldKernels.isPullback_productBaseChangeProj_snd
-- Descent of the isomorphism between the loci of finite fibres
#print axioms DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_restrict
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_graph_of_baseChange
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_iso_of_pointLocus_eq
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus_of_baseChange
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_derivedPullback_restrict_iso
#print axioms DCAG.FieldKernels.nonempty_derivedPullback_derivedPushforward_iso
#print axioms DCAG.FieldKernels.nonempty_derivedPullback_inDegreeZero_shift_iso
-- The isomorphism between the loci of points
#print axioms DCAG.FieldKernels.IsPartnerKernel.comp_eq_id_of_graph_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_graph
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus
#print axioms DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd_of_iso
#print axioms DCAG.FieldKernels.comp_eq_id_of_ker_graph_eq
#print axioms DCAG.FieldKernels.derivedPullbackIsoOfOpenImmersion
#print axioms DCAG.FieldKernels.derivedPushforwardRestrictOpenIso
#print axioms DCAG.FieldKernels.derivedSupp_inter_preimage_fst_eq_range
#print axioms DCAG.FieldKernels.derivedSupp_inter_range_eq
#print axioms DCAG.FieldKernels.isAnnihilatedByFunction_relativeDual
#print axioms DCAG.FieldKernels.isClosedImmersion_lift_id
#print axioms DCAG.FieldKernels.isClosedImmersion_lift_id_right
#print axioms DCAG.FieldKernels.ker_le_ker_of_relativeDual_iso
-- The dualizing complex and proper morphisms
#print axioms DCAG.FieldKernels.dualizingComplexIsoOfIsProper
#print axioms DCAG.FieldKernels.nonempty_dualizingComplex_iso_twistedStructureSheaf
#print axioms DCAG.FieldKernels.nonempty_twistedStructureSheaf_iso_dualizingComplex
#print axioms DCAG.FieldKernels.twistedInverseImageShriekIso
-- The integral transform of the exchanged kernel in both variables
#print axioms DCAG.FieldKernels.fourierMukaiSwapKernelIso_commSq
#print axioms DCAG.FieldKernels.fourierMukaiSwapKernelIso_hom_app
#print axioms DCAG.FieldKernels.fourierMukaiSwapKernelNatIso
#print axioms DCAG.FieldKernels.fourierMukaiSwapKernelNatIso_hom_app_app
#print axioms DCAG.FieldKernels.spanPullbackIso_commSq
#print axioms DCAG.FieldKernels.swapKernelFunctor_obj_obj
-- The integral transform of the exchanged kernel in both variables
#print axioms DCAG.FieldKernels.reverseTransformBifunctor
#print axioms DCAG.FieldKernels.swapKernelFunctor
-- The integral transform as a convolution
#print axioms DCAG.FieldKernels.baseProdCounitIso
#print axioms DCAG.FieldKernels.baseProdUnitIso
#print axioms DCAG.FieldKernels.compIsoOfConvolutionAssoc
#print axioms DCAG.FieldKernels.convolutionBaseProdIso_commSq
#print axioms DCAG.FieldKernels.fourierMukaiConvolutionNatIso
#print axioms DCAG.FieldKernels.isIso_fourierMukaiPr23_id
#print axioms DCAG.FieldKernels.spanConvolutionIso_commSq
-- The integral transform of the residue field of a closed point
#print axioms DCAG.FieldKernels.baseChangeInclusion_fst
#print axioms DCAG.FieldKernels.baseChangeInclusion_fst_assoc
#print axioms DCAG.FieldKernels.baseChangeInclusion_snd
#print axioms DCAG.FieldKernels.baseChangeInclusion_snd_assoc
#print axioms DCAG.FieldKernels.baseChangeInclusion_snd_fibreInclusion
#print axioms DCAG.FieldKernels.fibreInclusion_fst
#print axioms DCAG.FieldKernels.fibreInclusion_fst_assoc
#print axioms DCAG.FieldKernels.fibreInclusion_snd
#print axioms DCAG.FieldKernels.fibreInclusion_snd_assoc
#print axioms DCAG.FieldKernels.integralTransformPushforwardUnitIso
#print axioms DCAG.FieldKernels.integralTransformSkyscraperIso
#print axioms DCAG.FieldKernels.integralTransformSkyscraperIsoFibre
#print axioms DCAG.FieldKernels.isClosedImmersion_baseChangeInclusion
#print axioms DCAG.FieldKernels.isFinite_baseChangeInclusion_snd
#print axioms DCAG.FieldKernels.isIso_baseChangeInclusion_snd
#print axioms DCAG.FieldKernels.isOpenImmersion_baseChangeInclusion
#print axioms DCAG.FieldKernels.isPullback_baseChangeInclusion
-- The family of the transforms of points under translations
#print axioms DCAG.FieldKernels.boundedCoherentDerived_translationKernel
#print axioms DCAG.FieldKernels.derivedTensorObj
#print axioms DCAG.FieldKernels.derivedTensorObjIso
#print axioms DCAG.FieldKernels.exists_iso_translationTransform_skyscraperObj
#print axioms DCAG.FieldKernels.fibreInclusionSnd_imagePoint
#print axioms DCAG.FieldKernels.flat_familyAct_left
#print axioms DCAG.FieldKernels.flat_familyFst_left
#print axioms DCAG.FieldKernels.flat_familyProj_left
#print axioms DCAG.FieldKernels.flat_fst_left
#print axioms DCAG.FieldKernels.flat_of_field
#print axioms DCAG.FieldKernels.isNoetherian_tensorObj_left
#print axioms DCAG.FieldKernels.isProper_familyProj_left
#print axioms DCAG.FieldKernels.isPullback_left
#print axioms DCAG.FieldKernels.isPullback_translate
#print axioms DCAG.FieldKernels.isRelativelyPerfectOver_familySnd
#print axioms DCAG.FieldKernels.nonempty_derivedPullback_derivedPushforward_iso_of_torIndependent
#print axioms DCAG.FieldKernels.nonempty_derivedPushforward_tensor_iso
#print axioms DCAG.FieldKernels.nonempty_fibre_iso
#print axioms DCAG.FieldKernels.translationKernel
-- Translations transported by a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.IsPartnerKernel.exists_equivalence_boundedCoherentDerived
#print axioms DCAG.FieldKernels.IsPartnerKernel.isEquivalenceOn_translationTransform
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_mul_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.nonempty_translationTransform_one_iso
#print axioms DCAG.FieldKernels.IsPartnerKernel.translationTransformIso
#print axioms DCAG.FieldKernels.isEquivalence_translatePushforward
#print axioms DCAG.FieldKernels.isIso_translateHom
#print axioms DCAG.FieldKernels.properPushforward
#print axioms DCAG.FieldKernels.translatePushforward
#print axioms DCAG.FieldKernels.translatePushforwardMulIso
#print axioms DCAG.FieldKernels.translatePushforwardOneIso
-- Translations transported by a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.translateHom
#print axioms DCAG.FieldKernels.translationTransform
-- Integral transforms whose kernel is the structure sheaf of a closed subscheme
#print axioms DCAG.IntegralTransform.isEquivalenceOn_derivedPullback_comp_derivedPushforward
#print axioms DCAG.IntegralTransform.isEquivalenceOn_fourierMukai_of_isClosedImmersion
#print axioms DCAG.IntegralTransform.isEquivalenceOn_of_fullyFaithful
#print axioms DCAG.Equivalence.isEquivalenceOn_of_natIso
-- The composition of integral transforms is natural in the kernels
#print axioms AlgebraicGeometry.fourierMukaiMap_comp
#print axioms AlgebraicGeometry.fourierMukaiMap_comp_assoc
#print axioms AlgebraicGeometry.fourierMukaiMap_id
#print axioms AlgebraicGeometry.fourierMukaiMap_id_right
#print axioms AlgebraicGeometry.quasiCoherentFourierMukaiCompNatIso_commSq
-- The composition of integral transforms is natural in the kernels
#print axioms AlgebraicGeometry.fourierMukaiMap
-- The convolution of kernels is natural in the kernels
#print axioms AlgebraicGeometry.convolutionDiagonalKernelIso_commSq
#print axioms AlgebraicGeometry.derivedBaseChangeMap_commSq
#print axioms AlgebraicGeometry.diagonalKernelConvolutionIso_commSq
#print axioms AlgebraicGeometry.fourierMukaiConvolutionAssocIso_commSq
#print axioms AlgebraicGeometry.fourierMukaiConvolutionAssocLeft_commSq
#print axioms AlgebraicGeometry.fourierMukaiConvolutionAssocRight_commSq
#print axioms AlgebraicGeometry.fourierMukaiConvolutionMap_comp
#print axioms AlgebraicGeometry.fourierMukaiConvolutionMap_comp_assoc
#print axioms AlgebraicGeometry.fourierMukaiConvolutionMap_id
#print axioms AlgebraicGeometry.fourierMukaiQuadTensorMap
#print axioms AlgebraicGeometry.structPushforwardTensorIso_commSq
#print axioms CategoryTheory.CommSq.of_eq_top
#print axioms CategoryTheory.NatTrans.commSq
#print axioms CategoryTheory.NatTrans.commSq_comp
-- The convolution of kernels is natural in the kernels
#print axioms AlgebraicGeometry.fourierMukaiConvolutionMap
#print axioms AlgebraicGeometry.fourierMukaiConvolutionTensorMap
-- Integral transforms and convolutions as functors of several variables
#print axioms AlgebraicGeometry.convolutionAssocNatIso
#print axioms AlgebraicGeometry.convolutionAssocNatIso_hom_app_app_app_hom
#print axioms AlgebraicGeometry.convolutionDiagonalNatIso
#print axioms AlgebraicGeometry.convolutionDiagonalNatIso_hom_app_hom
#print axioms AlgebraicGeometry.diagonalConvolutionNatIso
#print axioms AlgebraicGeometry.diagonalConvolutionNatIso_hom_app_hom
#print axioms AlgebraicGeometry.fourierMukaiCompNatIso
#print axioms AlgebraicGeometry.fourierMukaiCompNatIso_hom_app_app_app
#print axioms AlgebraicGeometry.fourierMukaiDiagonalNatIso
#print axioms AlgebraicGeometry.fourierMukaiDiagonalNatIso_hom_app_hom
-- Integral transforms and convolutions as functors of several variables
#print axioms AlgebraicGeometry.convolutionBifunctor
#print axioms AlgebraicGeometry.fourierMukaiBifunctor
#print axioms CategoryTheory.ObjectProperty.bifunctorOfMap
#print axioms CategoryTheory.ObjectProperty.bifunctorOfMap_map_app
#print axioms CategoryTheory.ObjectProperty.bifunctorOfMap_obj_map
#print axioms CategoryTheory.ObjectProperty.bifunctorOfMap_obj_obj
-- Adjoints of integral transforms of schemes
#print axioms DCAG.IntegralTransform.associatedSpanQcIso
#print axioms DCAG.IntegralTransform.induction_on_site
#print axioms DCAG.IntegralTransform.isRelativelyPerfectOver_of_isEquivalenceOn
#print axioms DCAG.IntegralTransform.isRelativelyPerfectOver_of_isEquivalenceOn_site
#print axioms DCAG.IntegralTransform.isRelativelyPerfect_pull_schemeAssociated_iff
#print axioms DCAG.IntegralTransform.nonempty_adjunction_of_transport
#print axioms DCAG.IntegralTransform.nonempty_adjunction_relativeDual_fst
#print axioms DCAG.IntegralTransform.nonempty_adjunction_relativeDual_fst_site
#print axioms DCAG.IntegralTransform.nonempty_adjunction_relativeDual_snd
#print axioms DCAG.IntegralTransform.nonempty_adjunction_relativeDual_snd_site
#print axioms DCAG.IntegralTransform.pullAssociatedIso
#print axioms DCAG.IntegralTransform.schemeSpaceFibreProductIso_inv_fst
#print axioms DCAG.IntegralTransform.schemeSpaceFibreProductIso_inv_snd
#print axioms DCAG.IntegralTransform.spanQc
-- Adjoints of integral transforms of schemes
#print axioms DCAG.IntegralTransform.IsRelativelyPerfectOver
-- Base change of integral transforms of schemes and of the represented spaces
#print axioms DCAG.IntegralTransform.dbCoh_baseChangeKernel_schemeKernel_iff
#print axioms DCAG.IntegralTransform.isEquivalenceOn_dqc_fibreTransform_schemeKernel_iff
#print axioms DCAG.IntegralTransform.nonempty_schemeKernel_siteCubeMap_iso
#print axioms DCAG.IntegralTransform.schemeSpaceMap_siteCubeMap
#print axioms DCAG.IntegralTransform.siteCubeIso
#print axioms DCAG.IntegralTransform.siteCubeMap
#print axioms DCAG.IntegralTransform.siteCubeMap_fst
#print axioms DCAG.IntegralTransform.siteCubeMap_fst_assoc
#print axioms DCAG.IntegralTransform.siteCubeMap_snd
#print axioms DCAG.IntegralTransform.siteCubeMap_snd_assoc
-- Biduality for relatively perfect complexes on schemes
#print axioms DCAG.IntegralTransform.boundedCoherentDerived_relativeDual
#print axioms DCAG.IntegralTransform.boundedCoherentDerived_relativeDual_site
#print axioms DCAG.IntegralTransform.nonempty_relativeDual_relativeDual_iso
#print axioms DCAG.IntegralTransform.nonempty_relativeDual_relativeDual_iso_site
-- Coherence of the convolution of kernels on schemes
#print axioms DCAG.IntegralTransform.boundedCoherentDerived_of_isEquivalenceOn
#print axioms DCAG.IntegralTransform.boundedCoherentDerived_of_isEquivalenceOn_site
#print axioms DCAG.IntegralTransform.dminusCoh_schemeAssociated_obj
#print axioms DCAG.IntegralTransform.isEquivalenceOn_derivedQuasiCoherent_fourierMukai
#print axioms DCAG.IntegralTransform.isEquivalenceOn_derivedQuasiCoherent_fourierMukai_site
#print axioms DCAG.IntegralTransform.isPseudoCoherent_fourierMukaiConvolution
-- Noetherian base change of relative perfectness for schemes
#print axioms DCAG.IntegralTransform.boundedCoherentDerived_derivedPullback_of_flat
#print axioms DCAG.IntegralTransform.boundedCoherentDerived_tensor_derivedPullback
#print axioms DCAG.IntegralTransform.isRelativelyPerfectOver_derivedPullback_of_isPullback
#print axioms DCAG.IntegralTransform.isRelativelyPerfectOver_derivedPullback_of_isPullback_site
#print axioms DCAG.IntegralTransform.isRelativelyPerfect_schemeAssociated_iff
-- The relative dual on the Zariski and on the étale site
#print axioms DCAG.IntegralTransform.associatedQc
#print axioms DCAG.IntegralTransform.associatedQcStructureSheafIso
#print axioms DCAG.IntegralTransform.isEquivalence_pullQc
#print axioms DCAG.IntegralTransform.nonempty_pullQc_associatedQc_relativeDual_iso
#print axioms DCAG.IntegralTransform.pullTensorPushIso
#print axioms DCAG.IntegralTransform.pullTensorPushQcIso
#print axioms DCAG.IntegralTransform.pushforwardQcAssociatedIso
#print axioms DCAG.IntegralTransform.tensorPushforwardQcIso
#print axioms DCAG.IntegralTransform.tensorQcAssociatedIso
-- Flat base change for the twisted structure sheaf of a proper morphism of schemes
#print axioms DCAG.IntegralTransform.nonempty_associatedQc_twistedStructureSheaf_iso
#print axioms DCAG.IntegralTransform.nonempty_twistedStructureSheaf_fst_iso
#print axioms DCAG.IntegralTransform.nonempty_twistedStructureSheaf_iso_site
#print axioms DCAG.IntegralTransform.nonempty_twistedStructureSheaf_snd_iso
-- Invariants of Fourier–Mukai partners among proper schemes
#print axioms DCAG.CompleteIntersection.AreFourierMukaiPartners.connectedSpace
#print axioms DCAG.CompleteIntersection.AreFourierMukaiPartners.isCohenMacaulay_and_equidimensional
#print axioms DCAG.CompleteIntersection.AreFourierMukaiPartners.topologicalKrullDim_eq
#print axioms DCAG.Invariance.isCohenMacaulay_schemeSpace_iff
#print axioms PreconnectedSpace.of_subsingleton_connectedComponents
-- Objects isomorphic to a shift of the residue field of a closed point
#print axioms AlgebraicGeometry.Scheme.Modules.exists_epi_mono_residueFieldSkyscraperSheaf
#print axioms AlgebraicGeometry.Scheme.Modules.exists_iso_skyscraperObj_shift
-- Endomorphisms of the structure sheaf of a closed point
#print axioms AlgebraicGeometry.isField_end_unit_Spec
#print axioms DCAG.CompleteIntersection.eq_zero_of_hom_skyscraperObj_shift
#print axioms DCAG.CompleteIntersection.isField_end_skyscraperObj
#print axioms DCAG.CompleteIntersection.not_isZero_skyscraperObj
-- Isomorphisms between shifts of skyscraper sheaves
#print axioms DCAG.CompleteIntersection.derivedSupp_skyscraperObj
#print axioms DCAG.CompleteIntersection.eq_of_skyscraperObj_iso
#print axioms DCAG.CompleteIntersection.eq_of_skyscraperObj_shift_iso_shift
#print axioms DCAG.CompleteIntersection.eq_zero_of_skyscraperObj_iso_shift
-- Direct images of skyscraper sheaves
#print axioms DCAG.CompleteIntersection.nonempty_derivedPushforwardStructureSheaf_comp_iso
#print axioms DCAG.CompleteIntersection.nonempty_derivedPushforward_skyscraperObj_iso
#print axioms DCAG.CompleteIntersection.nonempty_skyscraperObj_iso
