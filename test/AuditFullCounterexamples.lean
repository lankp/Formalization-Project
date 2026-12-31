/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the counterexamples of `DerivedCategoriesAndAlgebraicGeometryFull`

The `#print axioms` lines of the declarations of the modules of
`library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean` on the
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
#print axioms AlgebraicGeometry.Space.SheafHomBaseChangeCounterexample.instIsGESheafHomQuotientDerived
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
#print axioms DCAG.AlgebraicSpace.dqc_quotientDerived
#print axioms DCAG.AlgebraicSpace.not_isIso_sheafHomPullbackMap_of_sq_eq_zero
#print axioms DCAG.AlgebraicSpace.not_isIso_qcHomPullbackMap_of_sq_eq_zero
#print axioms DCAG.AlgebraicSpace.exists_contains_spec_dualNumberRing_and_spec_field
#print axioms DCAG.AlgebraicSpace.exists_dualNumberEps_mul_eq
#print axioms
    DCAG.AlgebraicSpace.representedAffineCommRingCatHom_dualNumberClosedPointObj_eps
#print axioms DCAG.AlgebraicSpace.isPseudoCoherent_dualNumberResidue
#print axioms DCAG.AlgebraicSpace.isRelativelyPerfect_id_structureDerived
#print axioms DCAG.AlgebraicSpace.nonempty_sheafHom_dualNumberResidue_iso
#print axioms DCAG.AlgebraicSpace.nonempty_pull_dualNumberResidue_iso
#print axioms DCAG.AlgebraicSpace.nonempty_pull_structureDerived_dualNumber_iso
#print axioms DCAG.AlgebraicSpace.nonempty_homology_pull_sheafHom_dualNumberResidue_iso
#print axioms DCAG.AlgebraicSpace.nonempty_sheafHom_pull_dualNumberResidue_iso
#print axioms DCAG.AlgebraicSpace.isZero_homology_sheafHom_pull_dualNumberResidue
#print axioms DCAG.AlgebraicSpace.not_isIso_qcHomPullbackMap_dualNumber
#print axioms AlgebraicGeometry.Space.not_isIso_smallEtalePushforwardTrace_affineLineMap
#print axioms DCAG.AlgebraicSpace.not_isIso_smallEtalePushforwardTrace_affineLineMap

-- Example-Claim C.4 and Remark C.5 of [GL26]
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/FiniteHom.lean`)
#print axioms DCAG.AlgebraicSpace.finiteDimensional_hom_dbCoh_schemeSpace
#print axioms DCAG.AlgebraicSpace.finiteDimensional_hom_dbCoh_pullback
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/InternalHom/DirectSumShift.lean`)
#print axioms DCAG.AlgebraicSpace.additive_flip_curriedTensor_dqc
-- (`FourierMukaiTheory/BaseChange/Adjoints/DiagonalAdjointKernel.lean`)
#print axioms DCAG.BaseChange.rightAdjointKernelDiagSumIso
-- (`library/Preliminaries/DerivedCategories/CohomologySplitting.lean`)
#print axioms DerivedCategoryB.finiteSums_shiftClosure_single
-- (`Scheme/DerivedCategoriesOfVarieties/ClosedPointTransformations.lean`)
#print axioms AlgebraicGeometry.exists_natTrans_shift_one_pointObject
#print axioms AlgebraicGeometry.isIso_of_ne_zero_pointObject
#print axioms AlgebraicGeometry.finiteDimensional_hom_pointObject
-- (`library/TopicsForDerivedCategoriesInGeometry/Perfectness/Points/InvertibleTensor.lean`)
#print axioms DCAG.AlgebraicSpace.exists_iso_shift_structureObj_of_isInvertible
#print axioms DCAG.AlgebraicSpace.exists_tensorObj_push_structureObj_iso_shift
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/SelfExtensionOfPoints.lean`)
#print axioms DCAG.Duality.isLE_upperShriek_fieldSpace
#print axioms DCAG.Duality.finrank_hom_pointObject_shift_one
#print axioms DCAG.Duality.nontrivial_hom_pointObject_shift_one
#print axioms DCAG.Duality.exists_comp_eq_of_ne_zero
#print axioms DCAG.Duality.exists_natTrans_shift_one_app_eq
#print axioms DCAG.Duality.exists_natTrans_shift_one_notMem
-- (`Scheme/DerivedCategoriesOfVarieties/PointTransformation.lean`)
#print axioms AlgebraicGeometry.nonempty_iso_biprod_truncations
#print axioms AlgebraicGeometry.finiteSums_indecomposableCoherent
#print axioms AlgebraicGeometry.exists_natTrans_shift_one_quotientSkyscraper
-- (`library/SchemeTheory/Schemes/Modules/MapsFromSkyscraper.lean`)
#print axioms AlgebraicGeometry.Scheme.Modules.eq_zero_of_pointStalk_map_eq_zero
#print axioms AlgebraicGeometry.Scheme.Modules.exists_pointStalk_map_eq
-- (`library/SchemeTheory/Schemes/Modules/SupportedSections.lean`)
#print axioms AlgebraicGeometry.Scheme.Modules.exists_section_germ_eq_of_pow_smul_eq_zero
-- (`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfVarieties/ProperFiniteHom.lean`)
#print axioms AlgebraicGeometry.finiteDimensional_hom_shift_of_isRegular
-- (`FourierMukaiTheory/IntegralTransform/Kernels/BoundedCoherentTransform.lean`)
#print axioms DCAG.IntegralTransform.instCommShiftTransformDb
#print axioms DCAG.IntegralTransform.transformDbMap
#print axioms DCAG.IntegralTransform.instCommShiftTransformDbMap
#print axioms DCAG.IntegralTransform.transformDbBicone
#print axioms DCAG.IntegralTransform.diagDbTrans
-- (`FourierMukaiTheory/IntegralTransform/Kernels/DiagonalShift.lean`)
#print axioms DCAG.IntegralTransform.instCommShiftTensorRightUnitor
#print axioms DCAG.IntegralTransform.diagTransLeft
#print axioms DCAG.IntegralTransform.instCommShiftDiagTransLeft
#print axioms DCAG.IntegralTransform.isIso_diagTransLeft_app
-- (`FourierMukaiTheory/IntegralTransform/Kernels/DiagonalCounit.lean`)
#print axioms DCAG.IntegralTransform.diagTransLeft_app
#print axioms DCAG.IntegralTransform.diagShiftTrans_app
#print axioms DCAG.IntegralTransform.isDiagCompositeIso_diagCompositeIso
#print axioms DCAG.IntegralTransform.diagCompositeIso_hom_comp_counit
-- (`FourierMukaiTheory/IntegralTransform/Kernels/DiagonalSum.lean`)
#print axioms DCAG.IntegralTransform.diagSumAdjunction
#print axioms DCAG.IntegralTransform.instCommShiftDiagSumAutHom
#print axioms DCAG.IntegralTransform.diagSumBaseAdjunction_unit
#print axioms DCAG.IntegralTransform.diagSumAdjunction_unit_comp
#print axioms DCAG.IntegralTransform.diagCompositeIso
#print axioms DCAG.IntegralTransform.instCommShiftDiagCompositeIsoHom
#print axioms DCAG.IntegralTransform.diagSumAdjunction_unit_ne
-- (`FourierMukaiTheory/IntegralTransform/Kernels/DiagonalSumCounit.lean`)
#print axioms DCAG.IntegralTransform.diagSumAdjunction_counit_components
#print axioms DCAG.IntegralTransform.diagSumAdjunction_counit_ne
#print axioms DCAG.IntegralTransform.diagSumAut_hom_ne
-- (`FourierMukaiTheory/IntegralTransform/Kernels/InducedByKernels.lean`)
#print axioms DCAG.IntegralTransform.eq_diagDbIso_inv_comp_iff
#print axioms DCAG.IntegralTransform.eq_inv_comp_diagDbIso_hom_iff
#print axioms DCAG.IntegralTransform.natTrans_shift_one_eq_iff
#print axioms DCAG.IntegralTransform.commShift_diagSumAdjunction
#print axioms DCAG.IntegralTransform.diagSumAdjunction_counit_components_hom
#print axioms DCAG.IntegralTransform.diagSumAut_hom_app_hom_ne
#print axioms DCAG.IntegralTransform.exists_natTrans_shift_one_ne_of_isCurve
-- (`FourierMukaiTheory/IntegralTransform/Kernels/Linear.lean`)
#print axioms DCAG.IntegralTransform.linear_tensor_obj
-- (`FourierMukaiTheory/IntegralTransform/Kernels/NonInducedCounit.lean`)
#print axioms DCAG.IntegralTransform.exists_adjunction_counit_ne
#print axioms DCAG.IntegralTransform.exists_twist_ne
#print axioms DCAG.IntegralTransform.exists_adjunctions_ne
-- (`FourierMukaiTheory/IntegralTransform/Kernels/NonInducedUnit.lean`)
#print axioms DCAG.IntegralTransform.exists_natTrans_shift_one_notMem_dbCoh
#print axioms DCAG.IntegralTransform.exists_natTrans_shift_one_ne
#print axioms DCAG.IntegralTransform.perf_isRelativelyPerfect_diagSum
#print axioms DCAG.IntegralTransform.exists_adjunction_unit_ne
-- (`FourierMukaiTheory/IntegralTransform/Kernels/ProjectionShift.lean`)
#print axioms DCAG.IntegralTransform.instCommShiftPullTensorFlipIso
#print axioms DCAG.IntegralTransform.projNatLeft
#print axioms DCAG.IntegralTransform.instCommShiftProjNatLeft
#print axioms DCAG.IntegralTransform.isIso_projNatLeft_app
-- (`FourierMukaiTheory/IntegralTransform/Kernels/ShiftedKernel.lean`)
#print axioms DCAG.IntegralTransform.instCommShiftSpanTransformShiftIso
#print axioms DCAG.IntegralTransform.diagShiftTrans
#print axioms DCAG.IntegralTransform.instCommShiftDiagShiftTrans
#print axioms DCAG.IntegralTransform.isIso_diagShiftTrans_app
-- (`library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/SmoothProduct.lean`)
#print axioms DCAG.RelativelyPerfect.isRegularSpace_of_isSmoothHom_schemeSpace
#print axioms DCAG.RelativelyPerfect.isRegularSpace_pullback_schemeSpace
#print axioms DCAG.RelativelyPerfect.isRelativelyPerfect_of_isFlatHom_of_perf
-- (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/NonInducedUnit.lean`)
#print axioms DCAG.Examples.exists_isCurve_smooth_isProper_over_fieldObject
