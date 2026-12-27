/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the counterexamples of `FourierMukaiFull`

The `#print axioms` lines of the declarations of the modules of `FourierMukaiFull.lean` on the
counterexamples of [GL26]; each must report only `propext`, `Classical.choice` and `Quot.sound`.  It
needs the full AxiomMath build.
-/

-- Example 2.17 of GL26: the pullback of the internal Hom along a map of infinite tor-dimension
#print axioms AlgebraicGeometry.Space.tensorUnit_smallEtaleDerivedMonoidal
#print axioms AlgebraicGeometry.Space.exists_iso_sheafHom_structureDerived
#print axioms AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence_functor_map_bidualIso_hom
#print axioms AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso_hom
#print axioms AlgebraicGeometry.Space.edsOpenHom_hom
#print axioms AlgebraicGeometry.Space.edsEtaleHom_hom
#print axioms AlgebraicGeometry.Space.affineDerivedAssociated
#print axioms AlgebraicGeometry.Space.affineDerivedSections
#print axioms AlgebraicGeometry.Space.affineDerivedAdjunction
#print axioms AlgebraicGeometry.Space.affineDerivedAssociatedSingleUnitIso
#print axioms AlgebraicGeometry.Space.isIso_affineDerivedAdjunction_counit_app
#print axioms AlgebraicGeometry.Space.isLE_affineDerivedAssociated_obj
#print axioms AlgebraicGeometry.Space.isGE_affineDerivedSections_obj
#print axioms AlgebraicGeometry.Space.isLE_affineDerivedSections_obj
#print axioms CochainComplex.isoOfDEqZero
#print axioms CochainComplex.singleProj
#print axioms CochainComplex.singleProj_f_self
#print axioms CochainComplex.isLimitFan
#print axioms CochainComplex.nonnegConst
#print axioms CochainComplex.nonnegConst_d
#print axioms CochainComplex.nonnegConstXIso
#print axioms CochainComplex.isZero_nonnegConst_X
#print axioms CochainComplex.isoNonnegConst
#print axioms CochainComplex.nonposConst
#print axioms CochainComplex.nonposConst_d
#print axioms CochainComplex.nonposConstXIso
#print axioms CochainComplex.isZero_nonposConst_X
#print axioms CochainComplex.isoNonposConst
#print axioms CochainComplex.derivedIsLimitFan
#print axioms CochainComplex.derivedIsLimitFanNonnegConst
#print axioms CochainComplex.isZero_homology_nonnegConst
#print axioms ModuleCat.preservesLimitsOfShape_int_Q
#print axioms AlgebraicGeometry.RingedSite.preservesLimitsOfShape_derivedSheafHom_flip
#print axioms AlgebraicGeometry.Space.preservesLimitsOfShape_smallEtaleDerivedSheafHom_flip
#print axioms AlgebraicGeometry.Space.additive_smallEtaleDerivedSheafHom_flip
#print axioms AlgebraicGeometry.Space.sheafHomSingleUnitIso
#print axioms AlgebraicGeometry.Space.affineDerivedSectionsSingleUnitIso
#print axioms AlgebraicGeometry.Space.affineDerivedDualSections
#print axioms AlgebraicGeometry.Space.representedAffineAssociatedNonnegConstIso
#print axioms AlgebraicGeometry.Space.nonempty_single_nonnegConst_X_iso
#print axioms AlgebraicGeometry.Space.nonempty_affineDerivedDualSections_zeroDifferentialComplex_iso
#print axioms AlgebraicGeometry.Space.nonempty_sheafHom_zeroDifferentialComplex_iso
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.extendScalars_map_smul_id_eq_zero
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.exists_smul_id_comp_eq
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.subsingleton_ext_quot_self
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.quotToSelf
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.reduce_comp_quotToSelf
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.mono_quotToSelf
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.quotToSelf_comp_reduce
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.shortExact_quotToSelf_reduce
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.exact_quotToSelf_smul_id
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.nonempty_iso_quot_of_exact
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.isPseudoCoherent_quotientDerived
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.subsingleton_hom_quotientDerived_shift
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.isLE_sheafHom_quotientDerived
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.isGE_sheafHom_quotientDerived
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.qcohDerived_sheafHom_quotientDerived
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.exists_iso_homology_sections_sheafHom_associated_self
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.nonempty_homology_sections_sheafHom_quotientDerived_iso
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.nonempty_sheafHom_quotientDerived_iso
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.pullbackQuotientDerivedIso
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.extendedResolutionComplex_d_eq_zero
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.extendedResolutionComplex_d
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.isZero_extendedResolutionComplex_X
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.extendedResolutionComplexXIso
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.homologyPullbackQuotientDerivedIso
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.nonempty_pullback_quotientDerived_iso
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.nonempty_sheafHom_pullback_quotientDerived_iso
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.not_isZero_unit
#print axioms
    AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.nonempty_homology_pullback_sheafHomQuotientDerived_iso
#print axioms FourierMukai.AlgebraicSpace.quotientDerived_mem_Dqc
#print axioms FourierMukai.AlgebraicSpace.not_isIso_sheafHomPullbackMap_of_sq_eq_zero
#print axioms FourierMukai.AlgebraicSpace.not_isIso_qcHomPullbackMap_of_sq_eq_zero
#print axioms FourierMukai.AlgebraicSpace.exists_contains_spec_dualNumberRing_and_spec_field
#print axioms FourierMukai.AlgebraicSpace.exists_dualNumberEps_mul_eq
#print axioms
    FourierMukai.AlgebraicSpace.representedAffineCommRingCatHom_dualNumberClosedPointObj_eps
#print axioms FourierMukai.AlgebraicSpace.isPseudoCoherent_dualNumberResidue
#print axioms FourierMukai.AlgebraicSpace.isRelativelyPerfect_id_structureDerived
#print axioms FourierMukai.AlgebraicSpace.nonempty_sheafHom_dualNumberResidue_iso
#print axioms FourierMukai.AlgebraicSpace.nonempty_pull_dualNumberResidue_iso
#print axioms FourierMukai.AlgebraicSpace.nonempty_pull_structureDerived_dualNumber_iso
#print axioms FourierMukai.AlgebraicSpace.nonempty_homology_pull_sheafHom_dualNumberResidue_iso
#print axioms FourierMukai.AlgebraicSpace.nonempty_sheafHom_pull_dualNumberResidue_iso
#print axioms FourierMukai.AlgebraicSpace.isZero_homology_sheafHom_pull_dualNumberResidue
#print axioms FourierMukai.AlgebraicSpace.not_isIso_qcHomPullbackMap_dualNumber
#print axioms AlgebraicGeometry.Space.not_isIso_smallEtalePushforwardTrace_affineLineMap
#print axioms FourierMukai.AlgebraicSpace.not_isIso_smallEtalePushforwardTrace_affineLineMap

-- Example-Claim C.4 and Remark C.5 of [GL26]
-- (`FourierMukai/AlgebraicSpace/FiniteHom.lean`)
#print axioms FourierMukai.AlgebraicSpace.finiteDimensional_hom_dbCoh_schemeSpace
#print axioms FourierMukai.AlgebraicSpace.finiteDimensional_hom_dbCoh_pullback
-- (`FourierMukai/AlgebraicSpace/InternalHom/DirectSumShift.lean`)
#print axioms FourierMukai.AlgebraicSpace.additive_flip_curriedTensor_dqc
-- (`FourierMukai/BaseChange/Adjoints/DiagonalAdjointKernel.lean`)
#print axioms FourierMukai.BaseChange.rightAdjointKernelDiagSumIso
-- (`FourierMukai/ForStacks/Algebra/Homology/DerivedCategory/CohomologySplitting.lean`)
#print axioms DerivedCategoryB.finiteSums_shiftClosure_single
-- (`FourierMukai/ForStacks/AlgebraicGeometry/Curves/ClosedPointTransformations.lean`)
#print axioms AlgebraicGeometry.exists_natTrans_shift_one_pointObject
#print axioms AlgebraicGeometry.exists_natTrans_shift_one_notMem
-- (`FourierMukai/ForStacks/AlgebraicGeometry/Curves/PointTransformation.lean`)
#print axioms AlgebraicGeometry.nonempty_iso_biprod_truncations
#print axioms AlgebraicGeometry.finiteSums_indecomposableCoherent
#print axioms AlgebraicGeometry.exists_natTrans_shift_one_quotientSkyscraper
-- (`FourierMukai/ForStacks/AlgebraicGeometry/PointSheaf/MapsFromSkyscraper.lean`)
#print axioms AlgebraicGeometry.Scheme.Modules.eq_zero_of_pointStalk_map_eq_zero
#print axioms AlgebraicGeometry.Scheme.Modules.exists_pointStalk_map_eq
-- (`FourierMukai/ForStacks/AlgebraicGeometry/PointSheaf/SupportedSections.lean`)
#print axioms AlgebraicGeometry.Scheme.Modules.exists_section_germ_eq_of_pow_smul_eq_zero
-- (`FourierMukai/ForStacks/AlgebraicGeometry/ProperFiniteHom.lean`)
#print axioms AlgebraicGeometry.finiteDimensional_hom_shift_of_isRegular
-- (`FourierMukai/IntegralTransform/Kernels/BoundedCoherentTransform.lean`)
#print axioms FourierMukai.IntegralTransform.instCommShiftTransformDb
#print axioms FourierMukai.IntegralTransform.transformDbMap
#print axioms FourierMukai.IntegralTransform.commShift_transformDbMap
#print axioms FourierMukai.IntegralTransform.transformDbBicone
#print axioms FourierMukai.IntegralTransform.diagDbTrans
-- (`FourierMukai/IntegralTransform/Kernels/DiagonalShift.lean`)
#print axioms FourierMukai.IntegralTransform.commShift_tensorRightUnitor
#print axioms FourierMukai.IntegralTransform.diagTransLeft
#print axioms FourierMukai.IntegralTransform.commShift_diagTransLeft
#print axioms FourierMukai.IntegralTransform.isIso_diagTransLeft_app
-- (`FourierMukai/IntegralTransform/Kernels/DiagonalCounit.lean`)
#print axioms FourierMukai.IntegralTransform.diagTransLeft_app
#print axioms FourierMukai.IntegralTransform.diagShiftTrans_app
#print axioms FourierMukai.IntegralTransform.isDiagCompositeIso_diagCompositeIso
#print axioms FourierMukai.IntegralTransform.diagCompositeIso_hom_comp_counit
-- (`FourierMukai/IntegralTransform/Kernels/DiagonalSum.lean`)
#print axioms FourierMukai.IntegralTransform.diagSumAdjunction
#print axioms FourierMukai.IntegralTransform.commShift_diagSumAut_hom
#print axioms FourierMukai.IntegralTransform.diagSumBaseAdjunction_unit
#print axioms FourierMukai.IntegralTransform.diagSumAdjunction_unit_comp
#print axioms FourierMukai.IntegralTransform.diagCompositeIso
#print axioms FourierMukai.IntegralTransform.commShift_diagCompositeIso_hom
#print axioms FourierMukai.IntegralTransform.diagSumAdjunction_unit_ne
-- (`FourierMukai/IntegralTransform/Kernels/DiagonalSumCounit.lean`)
#print axioms FourierMukai.IntegralTransform.diagSumAdjunction_counit_components
#print axioms FourierMukai.IntegralTransform.diagSumAdjunction_counit_ne
#print axioms FourierMukai.IntegralTransform.diagSumAut_hom_ne
-- (`FourierMukai/IntegralTransform/Kernels/InducedByKernels.lean`)
#print axioms FourierMukai.IntegralTransform.eq_diagDbIso_inv_comp_iff
#print axioms FourierMukai.IntegralTransform.eq_inv_comp_diagDbIso_hom_iff
#print axioms FourierMukai.IntegralTransform.natTrans_shift_one_eq_iff
#print axioms FourierMukai.IntegralTransform.commShift_diagSumAdjunction
#print axioms FourierMukai.IntegralTransform.diagSumAdjunction_counit_components_hom
#print axioms FourierMukai.IntegralTransform.diagSumAut_hom_app_hom_ne
#print axioms FourierMukai.IntegralTransform.exists_natTrans_shift_one_ne_of_isCurve
-- (`FourierMukai/IntegralTransform/Kernels/Linear.lean`)
#print axioms FourierMukai.IntegralTransform.linear_tensor_obj
-- (`FourierMukai/IntegralTransform/Kernels/NonInducedCounit.lean`)
#print axioms FourierMukai.IntegralTransform.exists_adjunction_counit_ne
#print axioms FourierMukai.IntegralTransform.exists_twist_ne
#print axioms FourierMukai.IntegralTransform.exists_adjunctions_ne
-- (`FourierMukai/IntegralTransform/Kernels/NonInducedUnit.lean`)
#print axioms FourierMukai.IntegralTransform.exists_natTrans_shift_one_notMem_dbCoh
#print axioms FourierMukai.IntegralTransform.exists_natTrans_shift_one_ne
#print axioms FourierMukai.IntegralTransform.perf_isRelativelyPerfect_diagSum
#print axioms FourierMukai.IntegralTransform.exists_adjunction_unit_ne
-- (`FourierMukai/IntegralTransform/Kernels/ProjectionShift.lean`)
#print axioms FourierMukai.IntegralTransform.commShift_pullTensorFlipIso
#print axioms FourierMukai.IntegralTransform.projNatLeft
#print axioms FourierMukai.IntegralTransform.commShift_projNatLeft
#print axioms FourierMukai.IntegralTransform.isIso_projNatLeft_app
-- (`FourierMukai/IntegralTransform/Kernels/ShiftedKernel.lean`)
#print axioms FourierMukai.IntegralTransform.commShift_spanTransformShiftIso
#print axioms FourierMukai.IntegralTransform.diagShiftTrans
#print axioms FourierMukai.IntegralTransform.commShift_diagShiftTrans
#print axioms FourierMukai.IntegralTransform.isIso_diagShiftTrans_app
-- (`FourierMukai/RelativelyPerfect/SmoothProduct.lean`)
#print axioms FourierMukai.RelativelyPerfect.isRegularSpace_of_isSmoothHom_schemeSpace
#print axioms FourierMukai.RelativelyPerfect.isRegularSpace_pullback_schemeSpace
#print axioms FourierMukai.RelativelyPerfect.isRelativelyPerfect_of_isFlatHom_of_perf
-- (`FourierMukai/Examples/NonInducedUnit.lean`)
#print axioms FourierMukai.Examples.exists_isCurve_smooth_isProper_over_fieldObject
