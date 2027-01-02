/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the modules of `DerivedCategoriesAndAlgebraicGeometryFull` on duality, Serre
functors and mates

The `#print axioms` lines of the declarations of the modules of
`library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean` on the
upper shriek functor of étale morphisms, dualizing complexes, Gorenstein morphisms, relative Serre
functors, compactifications, the base change maps of the right adjoint of the direct image and the
base change morphisms of integral transforms; each must report only `propext`, `Classical.choice` and
`Quot.sound`.  It needs the full AxiomMath build.
-/

-- The upper shriek functor of a separated étale morphism, [GL26b] Lemma 3.2
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/EtaleShriekNatural.lean`)
#print axioms DCAG.Duality.isClosedImmersion_selfFibreDiag
#print axioms DCAG.Duality.pullQcSelfFibreSndCompDiagIso
#print axioms DCAG.Duality.diagCompactification
#print axioms DCAG.Duality.upperShriekDiagIso
#print axioms DCAG.Duality.upperShriekIdIso
#print axioms DCAG.Duality.nonempty_upperShriek_iso_id
#print axioms DCAG.Duality.isNoethSepFpHom_of_isEtale
#print axioms DCAG.Duality.isNoetherian_selfFibre
#print axioms DCAG.Duality.dplusQc_structureQcObj
#print axioms DCAG.Duality.nonempty_upperShriek_selfFibreFst_comp_diag
#print axioms DCAG.Duality.nonempty_upperShriek_structureQcObj_iso
#print axioms DCAG.Duality.tensorQcBiFlipStructureIso
#print axioms DCAG.Duality.pullQcTensorUpperShriekIso
#print axioms DCAG.Duality.upperShriekIsoPullQcOfStructureIso
#print axioms DCAG.Duality.nonempty_upperShriek_iso_pullQc_of_isEtale
#print axioms DCAG.Duality.opensSpace
#print axioms DCAG.Duality.opensInclusion
#print axioms DCAG.Duality.isOpenImmersion_opensInclusion
#print axioms DCAG.Duality.nonempty_upperShriek_iso_pullQc_opensInclusion

-- `f^!` of schemes and of algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/RepresentedShriek.lean`), and
-- dualizing complexes on a scheme and its small étale site
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DualityForSpaces/RepresentedDualizing.lean`)
#print axioms DCAG.Duality.nonempty_representedShriek_iso
#print axioms DCAG.Duality.nonempty_upperShriek_representedSpaceMap_iso_pullQc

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
#print axioms DCAG.Duality.isInvertible_iff_forall_exists_isInvertible_restrictFunctor
#print axioms DCAG.Duality.isInvertible_relativeDualizingComplexObj_iff
#print axioms DCAG.Duality.nonempty_upperShriek_comp_iso
#print axioms DCAG.Duality.exists_affine_charts_nonempty_upperShriek_iso
#print axioms DCAG.Duality.isInvertible_upperShriek_structureQcObj_iff_of_isAffine
#print axioms DCAG.Duality.isGorenstein_iff_isInvertible_upperShriek_structureQcObj
-- `f^!` of schemes and of algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/RepresentedShriek.lean`), and
-- dualizing complexes on a scheme and its small étale site
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DualityForSpaces/RepresentedDualizing.lean`)
#print axioms AlgebraicGeometry.Space.isDualizingOnRepresented_equivalence_functor_iff
-- [GL26b] Lemma 3.3 (`library/TopicsForDerivedCategoriesInGeometry/Duality/DualizingComplex.lean`)
#print axioms DCAG.Duality.isDualizingOnRepresented_upperShriek_obj
#print axioms DCAG.Duality.dplusQc_of_isDualizingComplexOnSpace
#print axioms DCAG.Duality.isDualizingComplexOnSpace_upperShriek_obj
#print axioms DCAG.Duality.isDualizingComplexOnSpace_representedSpace_iff
#print axioms DCAG.Duality.isDualizingComplexOnSpace_structureQcObj_of_isGorenstein
#print axioms DCAG.Duality.isDualizingComplexOnSpace_structureQcObj_fieldSpace
#print axioms DCAG.Duality.isDualizingComplexOnSpace_upperShriek_fieldSpace
-- Relative Serre functors, [GL26b] Section 4 (`Duality/SerreFunctor*.lean`,
-- `FourierMukaiTheory/Invariance/SerreFunctor*.lean`,
-- `FourierMukaiTheory/Invariance/PushforwardSheafHom.lean`)
#print axioms DCAG.AlgebraicSpace.sheafHomCurryIso
#print axioms DCAG.AlgebraicSpace.sheafHomSheafHomIso
#print axioms DCAG.Duality.SerreFunctor.isoApp
#print axioms DCAG.Duality.dualPushSheafHomIsoTensor
#print axioms DCAG.Duality.SerreFunctor.homEquiv
#print axioms DCAG.Duality.isIso_of_forall_perf_bijective_comp
#print axioms DCAG.Duality.SerreFunctor.nonempty_iso
#print axioms DCAG.Duality.SerreFunctor.ofIsInvertible
#print axioms DCAG.Duality.nonempty_serreFunctor_iff_isInvertible
#print axioms DCAG.Duality.tensorQcRightQcHomAdj₂
#print axioms DCAG.Duality.pushQcHomIso
#print axioms DCAG.Duality.dualPushQcHomIso
#print axioms DCAG.Duality.serreFunctorEquivQc
#print axioms DCAG.Duality.serreFunctorEquivQc_symm_iso
#print axioms DCAG.IntegralTransform.isIso_spanTransformLinearMap
#print axioms DCAG.Invariance.pushSheafHomIso
#print axioms DCAG.Invariance.dualPushSheafHomIso
#print axioms DCAG.Invariance.transferSerreFunctor
#print axioms DCAG.Invariance.isEquivalenceOn_dqc_and_perf
#print axioms DCAG.Invariance.pushSheafHomTransformIso
#print axioms DCAG.Invariance.dualPushSheafHomTransformIso
#print axioms DCAG.Invariance.pushSheafHomSerreTransformIso
#print axioms DCAG.Invariance.partnersSerreFunctor
#print axioms DCAG.Duality.nonempty_serreFunctor_iff_isGorenstein
#print axioms DCAG.Invariance.isGorenstein_iff_of_isEquivalenceOn
-- Base change of `(-)^×` along flat morphisms, [Nee23, Section 6]
#print axioms DerivedCategory.isZero_restrictScalars_obj_tensorObj
#print axioms DerivedCategory.isZero_leftAdjoint_obj_iff_isZero_rightAdjoint_obj
#print axioms DCAG.AlgebraicSpace.isZero_of_isZero_tensorObj_representedZariskiPullback
#print axioms
  DCAG.Duality.isZero_pullQc_iff_isZero_upperTimes_of_isClosedImmersion
#print axioms
  DCAG.Duality.isZero_tensorObj_pull_iff_isZero_tensorObj_upperTimes
#print axioms
  DCAG.Duality.isZero_of_isZero_tensorObj_upperTimes_of_isPullback
#print axioms
  DCAG.Duality.nonempty_upperTimes_structure_iso
#print axioms
  DCAG.Duality.isZero_of_isZero_tensorObj_upperTimes_of_isPullback_projectiveSpace
#print axioms
  DCAG.Duality.isZero_pullQc_pullQc_upperTimes_iff_of_projectiveBundle
#print axioms
  DCAG.Duality.isIso_map_upperTimesBaseChange_app_pushQc_iff_of_isQcqsHom
#print axioms
  DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app_pushQc
#print axioms
  DCAG.Duality.preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc_comp_pullQc
#print axioms
  DCAG.Duality.isZero_pullQc_pullQc_upperTimes_pushQc_iff
#print axioms DCAG.Duality.isIso_pullQc_map_chi
#print axioms
  DCAG.Duality.isZero_pullQc_pullQc_upperTimes_iff_of_isEtale
#print axioms
  DCAG.Duality.IsEtaleLocallyProjective.of_isPullback
#print axioms
  DCAG.Duality.IsEtaleLocallyProjective.baseChange
#print axioms
  DCAG.Duality.baseChange_of_compactifiedChart
-- [Nee23, Lemma 4.7] and the step from an étale cover in [Nee23, Proposition 6.8 (i), (ii)]
#print axioms
  AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullbackTensor_baseChange
#print axioms
  AlgebraicGeometry.Space.isIso_map_quasicoherentDerivedRightAdjointBaseChangeMap_app_tensor_iff
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_tensor_iff
#print axioms DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale
#print axioms
  DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isEtale
#print axioms
  DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale_of_isSmooth
#print axioms
  DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isEtale_of_isSmooth
#print axioms
  DCAG.Duality.isIso_pullQc_comp_map_upperTimesBaseChange_app
#print axioms
  DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_comp
#print axioms
  DCAG.Duality.isIso_pullQc_comp_map_of_isFlat_of_isSurjective
#print axioms
  DCAG.Duality.preservesCoproducts_comp_pullQc_comp_of_isFlat_of_isSurjective
#print axioms
  CategoryTheory.Limits.preservesColimitsOfShape_comp_of_isIso_map_imp
#print axioms DCAG.Duality.rightAdjointCompPullQcIso
#print axioms AlgebraicGeometry.Space.IsDualizingComplexOnSpace.of_iso

-- The base change morphisms of integral transforms, [GL26] Lemmas 6.11, 10.1, 10.2 and
-- Proposition 10.5
-- (`FourierMukaiTheory/BaseChange/CubeComponents.lean`,
-- `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/CubeMates.lean`)
#print axioms DCAG.BaseChange.alpha_app_eq_transformPullMap
#print axioms DCAG.BaseChange.beta_app_eq_transformPushMap
#print axioms DCAG.BaseChange.transformPullMap_comp_counit
#print axioms DCAG.BaseChange.isIso_transformPullMap_of_isFlat
#print axioms DCAG.BaseChange.isIso_transformPushMap_of_isFlat
#print axioms DCAG.BaseChange.exists_iso_app_eq_transformPullMap
#print axioms DCAG.BaseChange.exists_iso_app_eq_transformPushMap
#print axioms DCAG.BaseChange.mateEquiv_eq_of_app_eq
#print axioms DCAG.BaseChange.isIso_mateEquiv_symm_of_app_eq

-- Dualizing complexes of local rings and of schemes, [Lan26m] Reminder 9.7
-- (`library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/RegularLocal.lean`,
-- `library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/DualizingComplexStalk.lean`)
#print axioms Dualizing.IsDualizingComplex.exists_iso_shift
#print axioms Dualizing.IsDualizingComplex.exists_iso_single
#print axioms Dualizing.IsDualizingComplex.exists_iso_single_of_isRegularLocalRing
#print axioms DCAG.Duality.IsDualizingComplex.stalk

-- The base change of a dualizing complex along a regular local homomorphism, [Lan26m] Lemma 9.33 (1)
-- (`library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/RegularBaseChange.lean`,
-- `Scheme/DualityForSchemes/DualizingComplexRegularPullback.lean`)
#print axioms Dualizing.homShiftDerivedExtensionScalarsEquiv
#print axioms Dualizing.IsDualizingComplex.isDerivedHomothetyQuasiIso_derivedExtensionScalars
#print axioms Dualizing.IsDualizingComplex.exists_derivedHom_closedFiber_iso_single
#print axioms Dualizing.IsDualizingComplex.derivedExtensionScalars_of_isGorensteinLocalRing
#print axioms Dualizing.IsDualizingComplex.derivedExtensionScalars_of_isRegularRingHom
#print axioms DCAG.Duality.isDualizingComplex_pullbackQCoh_specMap_of_isRegularRingHom

-- Completions and strict henselizations of local G-rings, [Lan26m] Lemma 9.33 (3)
-- (`library/Preliminaries/MoreOnAlgebra/GRing/StrictHenselizationCompletion.lean`)
#print axioms IsLocalRing.IsHenselization.isRegularRingHom
#print axioms IsGRing.isRegularRingHom_adicCompletion
#print axioms IsGRing.isRegularRingHom_adicCompletion_strictHenselization

-- The trace map of a proper morphism of schemes, [Lan26m] Reminder 9.7 (2) and Lemma 9.8
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Defs.lean`,
-- `library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Basic.lean`)
#print axioms DCAG.Duality.bijective_pushforwardQCoh_map_comp_qcqsTrace
#print axioms DCAG.Duality.existsUnique_iso_qcqsTrace_comp
#print axioms DCAG.Duality.isIso_baseChangeQCoh
#print axioms DCAG.Duality.exists_iso_pullbackQCoh_map_qcqsTrace
#print axioms DCAG.Duality.isIso_qcqsTrace_app
#print axioms DCAG.Duality.isIso_pullbackQCoh_map_qcqsTrace

-- The two constructions of the `^*`-`^×` base change map agree
-- (`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/BetaBaseChangeMap.lean`)
#print axioms DCAG.BaseChange.theta_eq_squareBaseChange
#print axioms DCAG.BaseChange.dqcPullPushData_adj_eq_quasicoherentDerivedModuleAdjunction
#print axioms DCAG.BaseChange.betaLeftMate_eq_rightAdjointBaseChange_map
#print axioms DCAG.BaseChange.upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#print axioms DCAG.BaseChange.isIso_upperTimesBeta_app_iff
#print axioms DCAG.BaseChange.isIso_upperTimesBeta_app_of_isProper
#print axioms DCAG.BaseChange.betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap

-- Upper shriek base change along a proper flat morphism
-- (`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/UpperShriekBaseChange.lean`)
#print axioms DCAG.BaseChange.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
#print axioms DCAG.BaseChange.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper
#print axioms DCAG.BaseChange.rightAdjointBaseChange_map_eq_mateEquiv_inv

-- Killing a map into an object supported off an open subspace
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Annihilator.lean`)
#print axioms DCAG.Duality.exists_annihilator

-- Flat base change for `g^×` over algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/BaseChange.lean`)
#print axioms DCAG.Duality.upperTimesBaseChange
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isAffine

-- The map `χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` over algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Chi.lean`)
#print axioms DCAG.Duality.chi_naturality
#print axioms DCAG.Duality.isIso_chi_of_perf
#print axioms DCAG.Duality.isIso_chi_of_perf_of_isNoethSepFpHom

-- Two compactifications are dominated by a third
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Domination.lean`)
#print axioms DCAG.Duality.isPullback_of_isOpenImmersion_of_denseRange
#print axioms DCAG.Duality.exists_closure_fibreProduct
#print axioms DCAG.Duality.exists_dominating_compactification
#print axioms DCAG.Duality.nonempty_upperShriek_iso

-- The self-fibre product of an étale morphism and base change of the upper shriek functor
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/EtaleShriek.lean`)
#print axioms DCAG.Duality.pullQcIdIso
#print axioms DCAG.Duality.selfFibreFstIso
#print axioms DCAG.Duality.selfFibreSndIso

-- The base change map of `g^×` along a flat morphism, tested on a perfect generator
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/FlatBaseChange.lean`)
#print axioms DCAG.Duality.isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale

-- Flat base change for `g^×` and `f^!` on `D^+_qc`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/FlatBoundedBaseChange.lean`)
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_comp
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_comp
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isFlat

-- Flat base change for `g^×` where the base change has finite Tor-dimension
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/FlatPerfectBaseChange.lean`)
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect

-- `f^!` does not change along a morphism of compactifications
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Independence.lean`)
#print axioms DCAG.Duality.upperShriekIsoOfHom

-- Killing a map into the kernel of a finite localization
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Kill.lean`)
#print axioms DCAG.Duality.exists_kill
#print axioms DCAG.Duality.exists_kill_of_locallySmall

-- Compactifications exist (Nagata, Stacks 0F4D), and so do the data defining `ρ`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Nagata.lean`)
#print axioms DCAG.Duality.nonempty_compactification
#print axioms DCAG.Duality.nonempty_rhoData
#print axioms DCAG.Duality.isFiniteType_of_isNoethSepFpHom
#print axioms DCAG.Duality.nonempty_rhoData_of_isNoethSepFpHom

-- Restriction to an open subspace on `D_qc`: the kernel is detected by a compact object
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/OpenKernel.lean`)
#print axioms DCAG.Duality.isIso_openAdj_counit
#print axioms DCAG.Duality.exists_isCompactObject_isZero_pull_forall_isIso_unit
#print axioms DCAG.Duality.exists_kill_open

-- The base change map of `g^×` along an étale chart, on all of `D_qc`, for `g` proper and perfect
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/PerfectBaseChange.lean`)
#print axioms DCAG.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#print axioms DCAG.Duality.isPerfect_pull_push_of_isPerfect
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect

-- Projective compactification of a morphism between affine schemes
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Projective.lean`)
#print axioms DCAG.Duality.exists_isOpenImmersion_isProper_of_isAffine
#print axioms DCAG.Duality.exists_siteCompactification_of_isAffine
#print axioms DCAG.Duality.exists_compactification_dplusCoh_upperShriek

-- For proper `g`, the functor `g^×` commutes with restriction to opens on `D^+_qc`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/ProperRestriction.lean`)
#print axioms DCAG.Duality.isZero_pull_of_forall_exists_comp_eq_zero
#print axioms DCAG.Duality.exists_comp_eq_zero_upperTimes
#print axioms DCAG.Duality.isZero_pull_upperTimes_of_isProper
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isZero
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion

-- The map `ρ(f,g)` is invertible when `g ∘ f` is proper
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/RhoComposite.lean`)
#print axioms DCAG.Duality.isZero_upperTimes_of_range_subset
#print axioms DCAG.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#print axioms DCAG.Duality.isIso_rho_app_of_isProper_comp

-- GL26 Lemma 2.21, case (2): `ρ(f,g)` is invertible when `g` is proper
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/RhoProper.lean`)
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isClosed
#print axioms DCAG.Duality.isIso_rho_app_of_isProper

-- GL26 Lemma 2.23, first part: flat base change for `f^!`, over algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/ShriekBaseChange.lean`)
#print axioms DCAG.Duality.shriekBaseChange
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isEtale
#print axioms DCAG.Duality.isIso_shriekBaseChange_app_of_isOpenImmersion

-- `f^!` preserves `D^+_qc`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/ShriekBounded.lean`)
#print axioms DCAG.Duality.dplusQc_upperShriek

-- The map `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` over algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/Sigma.lean`)
#print axioms DCAG.Duality.sigma_naturality
#print axioms DCAG.Duality.isIso_sigma_of_perf
#print axioms DCAG.Duality.isIso_chi_and_isIso_sigma_of_perf

-- Coproducts can be tested after a flat surjective pullback
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/CoproductDescent.lean`)
#print axioms DCAG.Duality.reflectsIsomorphisms_pullQc
#print axioms DCAG.Duality.preservesCoproducts_of_comp_pullQc

-- Direct images along flat morphisms and `(-)^×`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/FlatDirectImage.lean`)
#print axioms DCAG.Duality.pushQcPullQcIso
#print axioms DCAG.Duality.pushQcUpperTimesIso
#print axioms DCAG.Duality.preservesColimit_comp_of_preservesColimit

-- The localizing argument for natural transformations out of `D_qc(Z)`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/Localizing.lean`)
#print axioms DCAG.Duality.isIso_of_isIso_app_of_isCompactObject

-- Base change after a flat morphism from a source of finite Tor-dimension
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/Pasting.lean`)
#print axioms DCAG.Duality.isIso_pullQc_map_upperTimesBaseChange_app

-- Cancelling a smooth morphism from a perfect composite, for algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/PerfectCancellation.lean`)
#print axioms DCAG.Duality.isPerfect_of_comp_of_isSmooth

-- Coproducts and `g^×` for a morphism that factors through a proper perfect one
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/ProjectiveCoproducts.lean`)
#print axioms DCAG.Duality.preservesCoproducts_upperTimes_of_isProper_of_isPerfect
#print axioms DCAG.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect

-- The functor `g^×` and restriction to open subspaces on all of `D_qc`
-- (`library/TopicsForDerivedCategoriesInGeometry/Duality/UnboundedRestriction.lean`)
#print axioms DCAG.Duality.annihilates_of_isPerfect_pull
#print axioms DCAG.Duality.isZero_pull_upperTimes_of_isPerfect_pull
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#print axioms DCAG.Duality.isPerfect_pull_push_of_isIso
#print axioms DCAG.Duality.isIso_upperTimesBaseChange_app_of_isIso

-- GL26 Lemmas 6.11 and 10.1 over algebraic spaces
-- (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/CubeIsomorphisms.lean`)
#print axioms DCAG.BaseChange.isIso_alpha_app_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc
#print axioms DCAG.BaseChange.flatBaseChangePulled
#print axioms DCAG.BaseChange.flatBaseChangeLeftQc_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_qcqs
