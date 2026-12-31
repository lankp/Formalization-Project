/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the examples in `DerivedCategoriesAndAlgebraicGeometryFull`

The `#print axioms` lines of the examples among the modules of
`library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean`, and of the counterexample of [GL26, Example 12.10]; each must report
only `propext`, `Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
-/

-- `FourierMukaiTheory/Examples/EllipticFibration/Autoequivalence.lean`:
#print axioms DCAG.Examples.Elliptic.isLeftAdjoint_resFunctor_transformOver
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_shift
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_of_iso
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transform_diagCone_of
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transform_diagCone_of_iso
#print axioms
    DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_diagIdeal_of_isSphericalFibre
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_diagIdeal
-- `FourierMukaiTheory/Examples/EllipticFibration/Central.lean`:
#print axioms DCAG.Examples.Elliptic.endUnitSection_globalSmul
#print axioms DCAG.Examples.Elliptic.mapDerivedCategory_id_app_single
#print axioms DCAG.Examples.Elliptic.centralNatTrans_app_structureObj
#print axioms DCAG.Examples.Elliptic.comp_eq_comp_shift
#print axioms DCAG.Examples.Elliptic.exists_eq_comp_shift_of_exists_eq_comp
-- `FourierMukaiTheory/Examples/EllipticFibration/Coherence.lean`:
#print axioms DCAG.Examples.Elliptic.isClosedImmersion_diagonal
#print axioms DCAG.Examples.Elliptic.isProperHom_diagonal
#print axioms DCAG.Examples.Elliptic.dbCoh_structureObj
#print axioms DCAG.Examples.Elliptic.dbCoh_diagCone
#print axioms DCAG.Examples.Elliptic.dbCoh_diagIdeal
-- `FourierMukaiTheory/Examples/EllipticFibration/DerivedSplitting.lean`:
#print axioms DCAG.Examples.Elliptic.DerivedSplitting.isSumOfShifts_of_isGE_of_isLE
#print axioms DCAG.Examples.Elliptic.DerivedSplitting.exists_isColimit_cofan_shift
-- `FourierMukaiTheory/Examples/EllipticFibration/DescentPremises.lean`:
#print axioms DCAG.Examples.Elliptic.isRelativelyPerfect_shift
#print axioms DCAG.Examples.Elliptic.IsEllipticFibration.isFlatHom_and_isPseudoCoherent_and_isRelPerfOver_diagIdeal
-- `FourierMukaiTheory/Examples/EllipticFibration/DiagonalIdeal.lean`:
#print axioms DCAG.Examples.Elliptic.diagIdealTriangle_distinguished
-- `FourierMukaiTheory/Examples/EllipticFibration/EllipticFibre.lean`:
#print axioms DCAG.Examples.Elliptic.isSphericalFibre_schemeSpaceMap
#print axioms DCAG.Examples.Elliptic.exists_isSphericalFibre_of_isEllipticFibration
-- `FourierMukaiTheory/Examples/EllipticFibration/EndPullback.lean`:
#print axioms DCAG.Examples.Elliptic.conj_map_eq
#print axioms DCAG.Examples.Elliptic.map_comp_hom_eq
#print axioms DCAG.Examples.Elliptic.conj_eq_of_comp_transpose
#print axioms DCAG.Examples.Elliptic.conj_pull_single_map
#print axioms
    DCAG.Examples.Elliptic.exists_eq_pull_map_of_forall_exists_comp_unitStructureMap
-- `FourierMukaiTheory/Examples/EllipticFibration/EndUnit.lean`:
#print axioms DCAG.Examples.Elliptic.endUnitSection_comp
#print axioms DCAG.Examples.Elliptic.isIso_endUnit_of_ne_zero
#print axioms DCAG.Examples.Elliptic.not_isZero_unit
#print axioms DCAG.Examples.Elliptic.isIso_of_ne_zero
#print axioms DCAG.Examples.Elliptic.not_isZero_structureObj
-- `FourierMukaiTheory/Examples/EllipticFibration/ExtUnit.lean`:
#print axioms DCAG.Examples.Elliptic.homStructureObjAddEquiv
#print axioms DCAG.Examples.Elliptic.homExtIsoClass_naturality
#print axioms DCAG.Examples.Elliptic.homStructureObjAddEquiv_naturality
-- `FourierMukaiTheory/Examples/EllipticFibration/ExtUnitLinear.lean`:
#print axioms DCAG.Examples.Elliptic.rightDerivedCompIso_inv_map_smul_id
#print axioms DCAG.Examples.Elliptic.structureExtOneAddEquiv_globalSmul_comp
-- `FourierMukaiTheory/Examples/EllipticFibration/FibrationBaseChange.lean`:
#print axioms DCAG.Examples.Elliptic.IsEllipticFibration.pullback_snd_self
#print axioms DCAG.Examples.Elliptic.isEllipticFibration_pullback
-- `FourierMukaiTheory/Examples/EllipticFibration/FibreGlobalFunctions.lean`:
#print axioms DCAG.Examples.Elliptic.globalFunctionsIsField_of_isIso
-- `FourierMukaiTheory/Examples/EllipticFibration/FibreTwist.lean`:
#print axioms DCAG.Examples.Elliptic.map_pullPushDbAdj_counit_app
#print axioms DCAG.Examples.Elliptic.hom_structureShiftDb_eq_zero
#print axioms DCAG.Examples.Elliptic.exists_indHom_structureShiftDb
#print axioms DCAG.Examples.Elliptic.exists_isColimit_pushDb
#print axioms DCAG.Examples.Elliptic.isSphericalFamily_structureShiftDb
#print axioms DCAG.Examples.Elliptic.isEquivalence_resFunctor_diagCone
-- `FourierMukaiTheory/Examples/EllipticFibration/FieldPoint.lean`:
#print axioms DCAG.Examples.Elliptic.homStructureObj_shift_eq_zero
#print axioms DCAG.Examples.Elliptic.exists_isColimit_cofan_of_dbCoh
-- `FourierMukaiTheory/Examples/EllipticFibration/GenericFibre.lean`:
#print axioms DCAG.Examples.Elliptic.isGenusOneCurve_of_smooth
#print axioms DCAG.Examples.Elliptic.hom_eq_schemeSpaceMap
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_fibreTransform_congr
#print axioms DCAG.Examples.Elliptic.isEllipticFibration_pullback_snd_hom
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_fibreTransform_idealSheaf_iff
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_fibreTransform_idealSheaf
#print axioms DCAG.Examples.Elliptic.isOpen_FMLocus_idealSheaf_of_genericFibre
#print axioms DCAG.Examples.Elliptic.primeFieldPoint_injective
#print axioms DCAG.Examples.Elliptic.isClosedPt_primeFieldPoint
#print axioms DCAG.Examples.Elliptic.finite_setOf_primeFieldPoint_notMem_FMLocus
#print axioms DCAG.Examples.Elliptic.finite_setOf_not_isEquivalenceOn_fibreTransform
#print axioms DCAG.Examples.Elliptic.isOpen_FMLocus_idealSheaf_structureSpaceMap
#print axioms DCAG.Examples.Elliptic.exists_model_isOpen_FMLocus_idealSheaf
-- `FourierMukaiTheory/Examples/EllipticFibration/IdealSheaf.lean`:
#print axioms DCAG.Examples.Elliptic.exists_eq_transpose_comp
#print axioms DCAG.Examples.Elliptic.eq_id_of_transpose_comp
#print axioms DCAG.Examples.Elliptic.exists_iso_map_comp_eq
#print axioms DCAG.Examples.Elliptic.epi_structureMap
#print axioms DCAG.Examples.Elliptic.exists_structureUnit_eq
#print axioms DCAG.Examples.Elliptic.nonempty_shift_structureCone_iso
#print axioms DCAG.Examples.Elliptic.nonempty_diagIdeal_iso
-- `FourierMukaiTheory/Examples/EllipticFibration/IdealSheafPullback.lean`:
#print axioms DCAG.Examples.Elliptic.isPullback_diagonal_cubeMap
#print axioms DCAG.Examples.Elliptic.torIndependent_diagonal_cubeMap
#print axioms DCAG.Examples.Elliptic.nonempty_baseChangeKernel_diagCone_iso
#print axioms DCAG.Examples.Elliptic.nonempty_baseChangeKernel_diagIdeal_iso
-- `FourierMukaiTheory/Examples/EllipticFibration/IdealSheafRelativelyPerfect.lean`:
#print axioms DCAG.Examples.Elliptic.isAffineHom_diagonal
#print axioms DCAG.Examples.Elliptic.dqc_diagCone
#print axioms DCAG.Examples.Elliptic.isRelativelyPerfect_diagCone
#print axioms DCAG.Examples.Elliptic.isRelativelyPerfect_fst_snd_diagCone
-- `FourierMukaiTheory/Examples/EllipticFibration/IdealSheafResults.lean`:
#print axioms DCAG.Examples.Elliptic.isRelativelyPerfect_fst_snd_idealSheaf
#print axioms DCAG.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso
#print axioms DCAG.Examples.Elliptic.isEquivalenceOn_transformOver_idealSheaf
-- `FourierMukaiTheory/Examples/EllipticFibration/StructureCone.lean`:
#print axioms DCAG.Examples.Elliptic.structureUnit_baseChange
#print axioms DCAG.Examples.Elliptic.nonempty_pull_structureCone_iso
-- `FourierMukaiTheory/Examples/EllipticFibration/StructureTransform.lean`:
#print axioms DCAG.Examples.Elliptic.pull_structureUnit_counit
#print axioms DCAG.Examples.Elliptic.structureUnit_projectionFormulaMap
-- `FourierMukaiTheory/Examples/EllipticFibration/TrivialDualizingSheaf.lean`:
#print axioms DCAG.Examples.Elliptic.IsGenusOneCurve.fibre_pullback_snd
#print axioms DCAG.Examples.Elliptic.isEllipticFibration_pullback_snd_schemeSpaceMap
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/SchemeTransform.lean`:
#print axioms DCAG.Examples.isEquivalenceOn_transformOver_diagKernel
-- `library/Preliminaries/HomologicalAlgebra/AdditiveCategories/BiprodEndomorphism.lean`:
#print axioms CategoryTheory.not_bijective_map_id_biprod
-- `FourierMukaiTheory/IntegralTransform/Kernels/KernelTriangle.lean`:
#print axioms DCAG.IntegralTransform.instCommShiftKernelFunctorMap
#print axioms DCAG.IntegralTransform.spanTransformShiftIso
#print axioms DCAG.IntegralTransform.spanTransform_distinguished
-- `FourierMukaiTheory/IntegralTransform/MonoKernel.lean`:
#print axioms DCAG.IntegralTransform.transformOverPullFstIso
-- `FourierMukaiTheory/Openness/Locus/UnboundedCounterexample.lean`:
#print axioms DCAG.Openness.not_isOpen_FMLocus_primeSkyscraperKernel
