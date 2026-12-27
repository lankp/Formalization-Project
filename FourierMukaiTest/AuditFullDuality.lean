/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the modules of `FourierMukaiFull` on duality, Serre functors and mates

The `#print axioms` lines of the declarations of the modules of `FourierMukaiFull.lean` on the
upper shriek functor of étale morphisms, dualizing complexes, Gorenstein morphisms, relative Serre
functors, the base change maps of the right adjoint of the direct image and the base change
morphisms of integral transforms; each must report only `propext`, `Classical.choice` and
`Quot.sound`.  It needs the full AxiomMath build.
-/

-- The upper shriek functor of a separated étale morphism, [GL26b] Lemma 3.2
-- (`FourierMukai/Duality/EtaleShriekNatural.lean`)
#print axioms FourierMukai.Duality.isClosedImmersion_selfFibreDiag
#print axioms FourierMukai.Duality.pullQcSelfFibreSndCompDiagIso
#print axioms FourierMukai.Duality.diagCompactification
#print axioms FourierMukai.Duality.upperShriekDiagIso
#print axioms FourierMukai.Duality.upperShriekIdIso
#print axioms FourierMukai.Duality.nonempty_upperShriek_iso_id
#print axioms FourierMukai.Duality.isNoethSepFpHom_of_isEtale
#print axioms FourierMukai.Duality.isNoetherian_selfFibre
#print axioms FourierMukai.Duality.dplusQc_structureQcObj
#print axioms FourierMukai.Duality.nonempty_upperShriek_selfFibreFst_comp_diag
#print axioms FourierMukai.Duality.nonempty_upperShriek_structureQcObj_iso
#print axioms FourierMukai.Duality.tensorQcBiFlipStructureIso
#print axioms FourierMukai.Duality.pullQcTensorUpperShriekIso
#print axioms FourierMukai.Duality.upperShriekIsoPullQcOfStructureIso
#print axioms FourierMukai.Duality.nonempty_upperShriek_iso_pullQc_of_isEtale
#print axioms FourierMukai.Duality.opensSpace
#print axioms FourierMukai.Duality.opensInclusion
#print axioms FourierMukai.Duality.isOpenImmersion_opensInclusion
#print axioms FourierMukai.Duality.nonempty_upperShriek_iso_pullQc_opensInclusion

-- `f^!` of schemes and of algebraic spaces (`FourierMukai/Duality/RepresentedShriek.lean`), and
-- dualizing complexes on a scheme and its small étale site
-- (`FourierMukai/ForStacks/AlgebraicGeometry/Spaces/RepresentedDualizing.lean`)
#print axioms FourierMukai.Duality.nonempty_representedShriek_iso
#print axioms FourierMukai.Duality.nonempty_upperShriek_representedSpaceMap_iso_pullQc

-- Gorenstein morphisms and invertibility of `f^!𝒪_X`, [GL26b] Lemma 4.3
#print axioms CategoryTheory.MonoidalCategory.isInvertible_obj_iff_of_tensorIso
#print axioms AlgebraicGeometry.Space.isPerfect_of_isInvertible
#print axioms AlgebraicGeometry.Scheme.Modules.isQuasicoherent_homology_of_isInvertible
#print axioms AlgebraicGeometry.Scheme.Modules.isInvertible_tilde_obj_iff
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mapDerivedCategory_obj_iso
#print axioms AlgebraicGeometry.Space.isInvertible_representedAffineDerivedAssociated_obj_iff
#print axioms AlgebraicGeometry.Space.isInvertible_representedDerivedAssociatedModule_obj_iff
#print axioms AlgebraicGeometry.Space.representedDualityObjIso
#print axioms AlgebraicGeometry.Space.isInvertible_representedDualityEquivalence_obj_iff
#print axioms Stacks.Duality.isInvertible_iff_forall_exists_isInvertible_restrictFunctor
#print axioms Stacks.Duality.isInvertible_relativeDualizingComplexObj_iff
#print axioms FourierMukai.Duality.nonempty_upperShriek_comp_iso
#print axioms FourierMukai.Duality.exists_affine_charts_nonempty_upperShriek_iso
#print axioms FourierMukai.Duality.isInvertible_upperShriek_structureQcObj_iff_of_isAffine
#print axioms FourierMukai.Duality.isGorenstein_iff_isInvertible_upperShriek_structureQcObj
-- `f^!` of schemes and of algebraic spaces (`FourierMukai/Duality/RepresentedShriek.lean`), and
-- dualizing complexes on a scheme and its small étale site
-- (`FourierMukai/ForStacks/AlgebraicGeometry/Spaces/RepresentedDualizing.lean`)
#print axioms AlgebraicGeometry.Space.isDualizingOnRepresented_equivalence_functor_iff
-- [GL26b] Lemma 3.3 (`FourierMukai/Duality/DualizingComplex.lean`)
#print axioms FourierMukai.Duality.isDualizingOnRepresented_upperShriek_obj
#print axioms FourierMukai.Duality.dplusQc_of_isDualizingComplexOnSpace
#print axioms FourierMukai.Duality.isDualizingComplexOnSpace_upperShriek_obj
#print axioms FourierMukai.Duality.isDualizingComplexOnSpace_representedSpace_iff
#print axioms FourierMukai.Duality.isDualizingComplexOnSpace_structureQcObj_of_isGorenstein
#print axioms FourierMukai.Duality.isDualizingComplexOnSpace_structureQcObj_fieldSpace
#print axioms FourierMukai.Duality.isDualizingComplexOnSpace_upperShriek_fieldSpace
-- Relative Serre functors, [GL26b] Section 4 (`FourierMukai/Duality/SerreFunctor*.lean`,
-- `FourierMukai/Invariance/SerreFunctor*.lean`, `FourierMukai/Invariance/PushforwardSheafHom.lean`)
#print axioms FourierMukai.AlgebraicSpace.sheafHomCurryIso
#print axioms FourierMukai.AlgebraicSpace.sheafHomSheafHomIso
#print axioms FourierMukai.Duality.SerreFunctor.isoApp
#print axioms FourierMukai.Duality.dualPushSheafHomIsoTensor
#print axioms FourierMukai.Duality.SerreFunctor.homEquiv
#print axioms FourierMukai.Duality.isIso_of_forall_perf_bijective_comp
#print axioms FourierMukai.Duality.SerreFunctor.nonempty_iso
#print axioms FourierMukai.Duality.SerreFunctor.ofIsInvertible
#print axioms FourierMukai.Duality.nonempty_serreFunctor_iff_isInvertible
#print axioms FourierMukai.Duality.tensorQcRightQcHomAdj₂
#print axioms FourierMukai.Duality.pushQcHomIso
#print axioms FourierMukai.Duality.dualPushQcHomIso
#print axioms FourierMukai.Duality.serreFunctorEquivQc
#print axioms FourierMukai.Duality.serreFunctorEquivQc_symm_iso
#print axioms FourierMukai.IntegralTransform.isIso_spanTransformLinearMap
#print axioms FourierMukai.Invariance.pushSheafHomIso
#print axioms FourierMukai.Invariance.dualPushSheafHomIso
#print axioms FourierMukai.Invariance.transferSerreFunctor
#print axioms FourierMukai.Invariance.isEquivalenceOn_dqc_and_perf
#print axioms FourierMukai.Invariance.isQcqsHom_snd_of_isNoetherianSpace
#print axioms FourierMukai.Invariance.pushSheafHomTransformIso
#print axioms FourierMukai.Invariance.dualPushSheafHomTransformIso
#print axioms FourierMukai.Invariance.pushSheafHomSerreTransformIso
#print axioms FourierMukai.Invariance.partnersSerreFunctor
#print axioms FourierMukai.Duality.nonempty_serreFunctor_iff_isGorenstein
#print axioms FourierMukai.Invariance.isGorenstein_iff_of_isEquivalenceOn
-- Base change of `(-)^×` along flat morphisms, [Nee23, Section 6]
#print axioms DerivedCategory.isZero_restrictScalars_obj_tensorObj
#print axioms DerivedCategory.isZero_leftAdjoint_obj_iff_isZero_rightAdjoint_obj
#print axioms FourierMukai.AlgebraicSpace.isZero_of_isZero_tensorObj_representedZariskiPullback
#print axioms
  FourierMukai.Duality.isZero_pullQc_iff_isZero_upperTimes_of_isClosedImmersion
#print axioms
  FourierMukai.Duality.isZero_tensorObj_pull_iff_isZero_tensorObj_upperTimes
#print axioms
  FourierMukai.Duality.isZero_of_isZero_tensorObj_upperTimes_of_isPullback
#print axioms
  FourierMukai.Duality.nonempty_upperTimes_structure_iso
#print axioms
  FourierMukai.Duality.isZero_of_isZero_tensorObj_upperTimes_of_isPullback_projectiveSpace
#print axioms
  FourierMukai.Duality.isZero_pullQc_pullQc_upperTimes_iff_of_projectiveBundle
#print axioms
  FourierMukai.Duality.isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom
#print axioms
  FourierMukai.Duality.isIso_pullQc_map_upperTimesBaseChange_app_pushQc
#print axioms
  FourierMukai.Duality.preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc_comp_pullQc
#print axioms
  FourierMukai.Duality.isZero_pullQc_pullQc_upperTimes_pushQc_iff
#print axioms FourierMukai.Duality.isIso_pullQc_map_chi
#print axioms
  FourierMukai.Duality.isZero_pullQc_pullQc_upperTimes_iff_of_isEtale
#print axioms
  FourierMukai.Duality.IsEtaleLocallyProjective.of_isPullback
#print axioms
  FourierMukai.Duality.IsEtaleLocallyProjective.baseChange
#print axioms
  FourierMukai.Duality.baseChange_of_compactifiedChart
-- [Nee23, Lemma 4.7] and the step from an étale cover in [Nee23, Proposition 6.8 (i), (ii)]
#print axioms
  AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullbackTensor_baseChange
#print axioms
  AlgebraicGeometry.Space.isIso_map_quasicoherentDerivedRightAdjointBaseChangeMap_app_tensor_iff
#print axioms FourierMukai.Duality.isIso_upperTimesBaseChange_app_tensor_iff
#print axioms FourierMukai.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale
#print axioms
  FourierMukai.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isEtale
#print axioms
  FourierMukai.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale_of_isSmooth
#print axioms
  FourierMukai.Duality.preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isEtale_of_isSmooth
#print axioms
  FourierMukai.Duality.isIso_pullQc_comp_map_upperTimesBaseChange_app
#print axioms
  FourierMukai.Duality.preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_comp
#print axioms
  FourierMukai.Duality.isIso_pullQc_comp_map_of_isFlat_of_isSurjective
#print axioms
  FourierMukai.Duality.preservesCoproducts_comp_pullQc_comp_of_isFlat_of_isSurjective
#print axioms
  CategoryTheory.Limits.preservesColimitsOfShape_comp_of_isIso_map_imp
#print axioms FourierMukai.Duality.rightAdjointCompPullQcIso
#print axioms AlgebraicGeometry.Space.IsDualizingComplexOnSpace.of_iso

-- The base change morphisms of integral transforms, [GL26] Lemmas 6.11, 10.1, 10.2 and
-- Proposition 10.5 (`FourierMukai/BaseChange/CubeComponents.lean`,
-- `FourierMukai/BaseChange/CubeMates.lean`)
#print axioms FourierMukai.BaseChange.alpha_app_eq_transformPullMap
#print axioms FourierMukai.BaseChange.beta_app_eq_transformPushMap
#print axioms FourierMukai.BaseChange.transformPullMap_comp_counit
#print axioms FourierMukai.BaseChange.isIso_transformPullMap_of_isFlat
#print axioms FourierMukai.BaseChange.isIso_transformPushMap_of_isFlat
#print axioms FourierMukai.BaseChange.exists_iso_app_eq_transformPullMap
#print axioms FourierMukai.BaseChange.exists_iso_app_eq_transformPushMap
#print axioms FourierMukai.BaseChange.mateEquiv_eq_of_app_eq
#print axioms FourierMukai.BaseChange.isIso_mateEquiv_symm_of_app_eq

-- Dualizing complexes of local rings and of schemes, [Lan26m] Reminder 9.7
-- (`FourierMukai/ForStacks/RingTheory/Dualizing/RegularLocal.lean`,
-- `FourierMukai/ForStacks/AlgebraicGeometry/Duality/DualizingComplexStalk.lean`)
#print axioms Dualizing.IsDualizingComplex.exists_iso_shift
#print axioms Dualizing.IsDualizingComplex.exists_iso_single
#print axioms Dualizing.IsDualizingComplex.exists_iso_single_of_isRegularLocalRing
#print axioms Stacks.Duality.IsDualizingComplex.stalk

-- The base change of a dualizing complex along a regular local homomorphism, [Lan26m] Lemma 9.33 (1)
-- (`FourierMukai/ForStacks/RingTheory/Dualizing/RegularBaseChange.lean`,
-- `FourierMukai/ForStacks/AlgebraicGeometry/Duality/DualizingComplexRegularPullback.lean`)
#print axioms Dualizing.homShiftDerivedExtensionScalarsEquiv
#print axioms Dualizing.IsDualizingComplex.isDerivedHomothetyQuasiIso_derivedExtensionScalars
#print axioms Dualizing.IsDualizingComplex.exists_derivedHom_closedFiber_iso_single
#print axioms Dualizing.IsDualizingComplex.derivedExtensionScalars_of_isGorensteinLocalRing
#print axioms Dualizing.IsDualizingComplex.derivedExtensionScalars_of_isRegularRingHom
#print axioms Stacks.Duality.isDualizingComplex_pullbackQCoh_specMap_of_isRegularRingHom

-- Completions and strict henselizations of local G-rings, [Lan26m] Lemma 9.33 (3)
-- (`FourierMukai/ForStacks/RingTheory/GRing/StrictHenselizationCompletion.lean`)
#print axioms IsLocalRing.IsHenselization.isRegularRingHom
#print axioms IsGRing.isRegularRingHom_adicCompletion
#print axioms IsGRing.isRegularRingHom_adicCompletion_strictHenselization

-- The trace map of a proper morphism of schemes, [Lan26m] Reminder 9.7 (2) and Lemma 9.8
-- (`FourierMukai/ForStacks/AlgebraicGeometry/Duality/ProperTrace/Defs.lean`,
-- `FourierMukai/ForStacks/AlgebraicGeometry/Duality/ProperTrace/Basic.lean`)
#print axioms Stacks.Duality.bijective_pushforwardQCoh_map_comp_qcqsTrace
#print axioms Stacks.Duality.existsUnique_iso_qcqsTrace_comp
#print axioms Stacks.Duality.isIso_baseChangeQCoh
#print axioms Stacks.Duality.exists_iso_pullbackQCoh_map_qcqsTrace
#print axioms Stacks.Duality.isIso_qcqsTrace_app
#print axioms Stacks.Duality.isIso_pullbackQCoh_map_qcqsTrace
