/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the examples in `FourierMukaiFull`

The `#print axioms` lines of the declarations of the modules of `FourierMukaiFull.lean` in
`FourierMukai/Examples/`, and of the counterexample of [GL26, Example 12.10]; each must report
only `propext`, `Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
-/

-- `FourierMukai/Examples/EllipticFibration/Autoequivalence.lean`:
#print axioms FourierMukai.Examples.Elliptic.isLeftAdjoint_resFunctor_transformOver
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_transformOver_shift
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_transformOver_of_iso
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_transform_diagCone_of
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_transform_diagCone_of_iso
#print axioms
    FourierMukai.Examples.Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_isSphericalFibre
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_transformOver_diagIdeal
-- `FourierMukai/Examples/EllipticFibration/Central.lean`:
#print axioms FourierMukai.Examples.Elliptic.endUnitSection_globalSmul
#print axioms FourierMukai.Examples.Elliptic.mapDerivedCategory_id_app_single
#print axioms FourierMukai.Examples.Elliptic.centralNatTrans_app_structureObj
#print axioms FourierMukai.Examples.Elliptic.comp_eq_comp_shift
#print axioms FourierMukai.Examples.Elliptic.exists_eq_comp_shift_of_exists_eq_comp
-- `FourierMukai/Examples/EllipticFibration/Coherence.lean`:
#print axioms FourierMukai.Examples.Elliptic.isClosedImmersion_diagonal
#print axioms FourierMukai.Examples.Elliptic.isProperHom_diagonal
#print axioms FourierMukai.Examples.Elliptic.dbCoh_structureObj
#print axioms FourierMukai.Examples.Elliptic.dbCoh_diagCone
#print axioms FourierMukai.Examples.Elliptic.dbCoh_diagIdeal
-- `FourierMukai/Examples/EllipticFibration/DerivedSplitting.lean`:
#print axioms FourierMukai.Examples.Elliptic.DerivedSplitting.isSumOfShifts_of_isGE_of_isLE
#print axioms FourierMukai.Examples.Elliptic.DerivedSplitting.exists_isColimit_cofan_shift
-- `FourierMukai/Examples/EllipticFibration/DescentPremises.lean`:
#print axioms FourierMukai.Examples.Elliptic.isRelativelyPerfect_shift
#print axioms FourierMukai.Examples.Elliptic.IsEllipticFibration.descentAscent_hypotheses_diagIdeal
-- `FourierMukai/Examples/EllipticFibration/DiagonalIdeal.lean`:
#print axioms FourierMukai.Examples.Elliptic.diagIdealTriangle_distinguished
-- `FourierMukai/Examples/EllipticFibration/EllipticFibre.lean`:
#print axioms FourierMukai.Examples.Elliptic.isSphericalFibre_schemeSpaceMap
#print axioms FourierMukai.Examples.Elliptic.exists_isSphericalFibre_of_isEllipticFibration
-- `FourierMukai/Examples/EllipticFibration/EndPullback.lean`:
#print axioms FourierMukai.Examples.Elliptic.conj_map_eq
#print axioms FourierMukai.Examples.Elliptic.map_comp_hom_eq
#print axioms FourierMukai.Examples.Elliptic.conj_eq_of_comp_transpose
#print axioms FourierMukai.Examples.Elliptic.conj_pull_single_map
#print axioms
    FourierMukai.Examples.Elliptic.exists_eq_pull_map_of_forall_exists_comp_unitStructureMap
-- `FourierMukai/Examples/EllipticFibration/EndUnit.lean`:
#print axioms FourierMukai.Examples.Elliptic.endUnitSection_comp
#print axioms FourierMukai.Examples.Elliptic.isIso_endUnit_of_ne_zero
#print axioms FourierMukai.Examples.Elliptic.not_isZero_unit
#print axioms FourierMukai.Examples.Elliptic.isIso_of_ne_zero
#print axioms FourierMukai.Examples.Elliptic.not_isZero_structureObj
-- `FourierMukai/Examples/EllipticFibration/ExtUnit.lean`:
#print axioms FourierMukai.Examples.Elliptic.homStructureObjAddEquiv
#print axioms FourierMukai.Examples.Elliptic.homExtIsoClass_naturality
#print axioms FourierMukai.Examples.Elliptic.homStructureObjAddEquiv_naturality
-- `FourierMukai/Examples/EllipticFibration/ExtUnitLinear.lean`:
#print axioms FourierMukai.Examples.Elliptic.rightDerivedCompIso_inv_map_smul_id
#print axioms FourierMukai.Examples.Elliptic.structureExtOneAddEquiv_globalSmul_comp
-- `FourierMukai/Examples/EllipticFibration/FibrationBaseChange.lean`:
#print axioms FourierMukai.Examples.Elliptic.IsEllipticFibration.pullback_snd_self
#print axioms FourierMukai.Examples.Elliptic.isEllipticFibration_pullback
-- `FourierMukai/Examples/EllipticFibration/FibreGlobalFunctions.lean`:
#print axioms FourierMukai.Examples.Elliptic.globalFunctionsIsField_of_isIso
-- `FourierMukai/Examples/EllipticFibration/FibreTwist.lean`:
#print axioms FourierMukai.Examples.Elliptic.map_pullPushDbAdj_counit_app
#print axioms FourierMukai.Examples.Elliptic.hom_structureShiftDb_eq_zero
#print axioms FourierMukai.Examples.Elliptic.exists_indHom_structureShiftDb
#print axioms FourierMukai.Examples.Elliptic.exists_isColimit_pushDb
#print axioms FourierMukai.Examples.Elliptic.isSphericalFamily_structureShiftDb
#print axioms FourierMukai.Examples.Elliptic.isEquivalence_resFunctor_diagCone
-- `FourierMukai/Examples/EllipticFibration/FieldPoint.lean`:
#print axioms FourierMukai.Examples.Elliptic.homStructureObj_shift_eq_zero
#print axioms FourierMukai.Examples.Elliptic.exists_isColimit_cofan_of_dbCoh
-- `FourierMukai/Examples/EllipticFibration/GenericFibre.lean`:
#print axioms FourierMukai.Examples.Elliptic.isGenusOneCurve_of_smooth
#print axioms FourierMukai.Examples.Elliptic.hom_eq_schemeSpaceMap
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_fibreTransform_congr
#print axioms FourierMukai.Examples.Elliptic.isEllipticFibration_pullback_snd_hom
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_fibreTransform_idealSheaf_iff
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_fibreTransform_idealSheaf
#print axioms FourierMukai.Examples.Elliptic.isOpen_FMLocus_idealSheaf_of_genericFibre
#print axioms FourierMukai.Examples.Elliptic.primeFieldPoint_injective
#print axioms FourierMukai.Examples.Elliptic.isClosedPt_primeFieldPoint
#print axioms FourierMukai.Examples.Elliptic.finite_setOf_primeFieldPoint_notMem_FMLocus
#print axioms FourierMukai.Examples.Elliptic.finite_setOf_not_isEquivalenceOn_fibreTransform
#print axioms FourierMukai.Examples.Elliptic.isOpen_FMLocus_idealSheaf_structureSpaceMap
#print axioms FourierMukai.Examples.Elliptic.exists_model_isOpen_FMLocus_idealSheaf
-- `FourierMukai/Examples/EllipticFibration/IdealSheaf.lean`:
#print axioms FourierMukai.Examples.Elliptic.exists_eq_transpose_comp
#print axioms FourierMukai.Examples.Elliptic.eq_id_of_transpose_comp
#print axioms FourierMukai.Examples.Elliptic.exists_iso_map_comp_eq
#print axioms FourierMukai.Examples.Elliptic.epi_structureMap
#print axioms FourierMukai.Examples.Elliptic.exists_structureUnit_eq
#print axioms FourierMukai.Examples.Elliptic.nonempty_shift_structureCone_iso
#print axioms FourierMukai.Examples.Elliptic.nonempty_diagIdeal_iso
-- `FourierMukai/Examples/EllipticFibration/IdealSheafPullback.lean`:
#print axioms FourierMukai.Examples.Elliptic.isPullback_diagonal_cubeMap
#print axioms FourierMukai.Examples.Elliptic.torIndependent_diagonal_cubeMap
#print axioms FourierMukai.Examples.Elliptic.nonempty_baseChangeKernel_diagCone_iso
#print axioms FourierMukai.Examples.Elliptic.nonempty_baseChangeKernel_diagIdeal_iso
-- `FourierMukai/Examples/EllipticFibration/IdealSheafRelativelyPerfect.lean`:
#print axioms FourierMukai.Examples.Elliptic.isAffineHom_diagonal
#print axioms FourierMukai.Examples.Elliptic.dqc_diagCone
#print axioms FourierMukai.Examples.Elliptic.isRelativelyPerfect_diagCone
#print axioms FourierMukai.Examples.Elliptic.isRelativelyPerfect_fst_snd_diagCone
-- `FourierMukai/Examples/EllipticFibration/IdealSheafResults.lean`:
#print axioms FourierMukai.Examples.Elliptic.isRelativelyPerfect_fst_snd_idealSheaf
#print axioms FourierMukai.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso
#print axioms FourierMukai.Examples.Elliptic.isEquivalenceOn_transformOver_idealSheaf
-- `FourierMukai/Examples/EllipticFibration/StructureCone.lean`:
#print axioms FourierMukai.Examples.Elliptic.structureUnit_baseChange
#print axioms FourierMukai.Examples.Elliptic.nonempty_pull_structureCone_iso
-- `FourierMukai/Examples/EllipticFibration/StructureTransform.lean`:
#print axioms FourierMukai.Examples.Elliptic.pull_structureUnit_counit
#print axioms FourierMukai.Examples.Elliptic.structureUnit_projectionFormulaMap
-- `FourierMukai/Examples/EllipticFibration/TrivialDualizingSheaf.lean`:
#print axioms FourierMukai.Examples.Elliptic.IsGenusOneCurve.fibre_pullback_snd
#print axioms FourierMukai.Examples.Elliptic.isEllipticFibration_pullback_snd_schemeSpaceMap
-- `FourierMukai/Examples/SchemeTransform.lean`:
#print axioms FourierMukai.Examples.isEquivalenceOn_transformOver_diagKernel
-- `FourierMukai/ForStacks/CategoryTheory/Linear/BiprodEndomorphism.lean`:
#print axioms CategoryTheory.not_bijective_map_id_biprod
-- `FourierMukai/IntegralTransform/Kernels/KernelTriangle.lean`:
#print axioms FourierMukai.IntegralTransform.kernelFunctorMap_commShift
#print axioms FourierMukai.IntegralTransform.spanTransformShiftIso
#print axioms FourierMukai.IntegralTransform.spanTransform_distinguished
-- `FourierMukai/IntegralTransform/MonoKernel.lean`:
#print axioms FourierMukai.IntegralTransform.transformOverPullFstIso
-- `FourierMukai/Openness/Locus/UnboundedCounterexample.lean`:
#print axioms FourierMukai.Openness.not_isOpen_FMLocus_primeSkyscraperKernel
