/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiSpaces

/-!
# Axiom audit of the algebraic-space layer

`#print axioms` for the definitions and non-vacuity theorems on algebraic spaces.  It lives in the
`FourierMukaiSpaces` library, not in `FourierMukaiTest/Audit.lean`, because importing
`FourierMukaiSpaces` there would make the default build compile AxiomMath.  Every line must print a
subset of `propext`, `Classical.choice`, `Quot.sound`.
-/


-- Categories (GL26 §2.2)
#print axioms FourierMukai.AlgebraicSpace.Dqc
#print axioms FourierMukai.AlgebraicSpace.Dbqc
#print axioms FourierMukai.AlgebraicSpace.DminusCoh
#print axioms FourierMukai.AlgebraicSpace.DbCoh
#print axioms FourierMukai.AlgebraicSpace.Perf
#print axioms FourierMukai.AlgebraicSpace.supp
#print axioms FourierMukai.AlgebraicSpace.DqcSupported
#print axioms FourierMukai.AlgebraicSpace.cohomologySupportedOn_iff_supp_subset
-- Functors
#print axioms FourierMukai.AlgebraicSpace.pull
#print axioms FourierMukai.AlgebraicSpace.push
#print axioms FourierMukai.AlgebraicSpace.pullPushAdj
#print axioms FourierMukai.AlgebraicSpace.tensor
#print axioms FourierMukai.AlgebraicSpace.isLE_tensorObj
-- Definitions 4.1 and 5.1
#print axioms FourierMukai.RelativelyPerfect.IsRelativelyPerfect
#print axioms FourierMukai.RelativelyPerfect.IsQuasiPerfect
-- Integral transforms (GL26 §2.3)
#print axioms FourierMukai.IntegralTransform.transform
#print axioms FourierMukai.IntegralTransform.transformOver
#print axioms FourierMukai.IntegralTransform.isZero_transform_of_isZero
#print axioms FourierMukai.IntegralTransform.isZero_transformOver_of_isZero
-- Non-vacuity
#print axioms FourierMukai.AlgebraicSpace.baseSpace
#print axioms FourierMukai.AlgebraicSpace.Dqc_of_isZero
#print axioms FourierMukai.AlgebraicSpace.Dbqc_of_isZero
#print axioms FourierMukai.AlgebraicSpace.DminusQc_of_isZero
#print axioms FourierMukai.AlgebraicSpace.DminusCoh_of_isZero
#print axioms FourierMukai.AlgebraicSpace.Perf_of_isZero
#print axioms FourierMukai.AlgebraicSpace.IsPseudoCoherent_of_isZero
#print axioms FourierMukai.AlgebraicSpace.DbCoh_of_isZero
#print axioms FourierMukai.AlgebraicSpace.DqcSupported_univ_of_isZero
#print axioms FourierMukai.AlgebraicSpace.isRelativelyPerfect_of_isZero
#print axioms FourierMukai.AlgebraicSpace.isQuasiPerfect_of_isZero
#print axioms FourierMukai.AlgebraicSpace.isCoherentOnSite_of_isZero
-- GL26 headline statements over spaces: notions
#print axioms FourierMukai.CategoricalPreliminaries.FullyFaithfulOn
#print axioms FourierMukai.CategoricalPreliminaries.IsEquivalenceOn
#print axioms FourierMukai.CategoricalPreliminaries.FFOrEquivOn
#print axioms FourierMukai.AlgebraicSpace.IsNoetherianSpace
#print axioms FourierMukai.AlgebraicSpace.IsProperHom
#print axioms FourierMukai.AlgebraicSpace.IsFlatHom
#print axioms FourierMukai.AlgebraicSpace.IsFiniteTypeHom
#print axioms FourierMukai.AlgebraicSpace.IsQuasiAffineHom
#print axioms FourierMukai.AlgebraicSpace.Pts
#print axioms FourierMukai.AlgebraicSpace.instTopologicalSpacePts
#print axioms FourierMukai.AlgebraicSpace.ptsMap
#print axioms FourierMukai.AlgebraicSpace.Representative
#print axioms FourierMukai.AlgebraicSpace.Representative.hom
#print axioms FourierMukai.AlgebraicSpace.IsClosedPt
#print axioms FourierMukai.AlgebraicSpace.fieldObject
#print axioms FourierMukai.AlgebraicSpace.fieldSpace
#print axioms FourierMukai.AlgebraicSpace.ofHom
#print axioms FourierMukai.IntegralTransform.cubeMap
#print axioms FourierMukai.IntegralTransform.baseChangeKernel
#print axioms FourierMukai.IntegralTransform.fibreTransform
#print axioms FourierMukai.Openness.fmLocus
#print axioms FourierMukai.Openness.FMLocus
#print axioms FourierMukai.Openness.fmLocusOfIsProper
#print axioms FourierMukai.Openness.FMLocusOfIsProper
-- restriction of functors to full subcategories
#print axioms FourierMukai.CategoricalPreliminaries.IsEquivalenceOn.fullyFaithfulOn
-- LP26 Corollary 1.2, affine base case (FourierMukai/AlgebraicSpace/Affine/)
#print axioms FourierMukai.AlgebraicSpace.Affine.associated
#print axioms FourierMukai.AlgebraicSpace.Affine.zeroLocusPoints
-- GL26 Lemma A.9 (`lem:preferred_eq_class`), compact generation of `D_{qc,Z}(X)`
-- (`FourierMukai/AlgebraicSpace/Supported/`)
-- GL26 Lemma A.9, preferred-class clause
-- (`FourierMukai/AlgebraicSpace/Supported/DetectsBelow.lean`)
-- LP26 §5 over algebraic spaces (`FourierMukai/WeakApproximability/AlgebraicSpace/`)
-- LP26 Lemma 5.9 over algebraic spaces
-- (`FourierMukai/WeakApproximability/AlgebraicSpace/PseudoCoherent.lean`)
-- Compact generators, GL26 Lemmas 2.4 and 2.5
-- (`FourierMukai/CategoricalPreliminaries/ClassicalGenerators.lean`)
#print axioms
    FourierMukai.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting
#print axioms FourierMukai.CategoricalPreliminaries.isLocalizingGenerator_of_isZeroDetecting
#print axioms
    FourierMukai.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms FourierMukai.CategoricalPreliminaries.singlyCompactlyGenerated_iff
-- LP26 Theorem 1.1 (`FourierMukai/WeakApproximability/Gluing.lean`)
#print axioms FourierMukai.WeakApproximability.exists_weakApproximationData_of_generator
#print axioms FourierMukai.WeakApproximability.eventually_hom_shift_eq_zero_of_isZeroDetecting
#print axioms FourierMukai.WeakApproximability.eventually_hom_shift_eq_zero_of_isWeaklyApproximable
#print axioms FourierMukai.WeakApproximability.exists_gluingSetup
#print axioms FourierMukai.WeakApproximability.exists_gluingSetup_of_le
#print axioms FourierMukai.WeakApproximability.tStructureEquivalent_of_inPreferredClass
#print axioms FourierMukai.WeakApproximability.inPreferredClass_of_weakApproximationData_univ
#print axioms FourierMukai.WeakApproximability.exists_weakApproximationData_of_inPreferredClass
#print axioms FourierMukai.WeakApproximability.tStructureEquivalent_gluedTStructure
#print axioms FourierMukai.WeakApproximability.inPreferredClass_gluedTStructure
-- LP26 Theorem 1.1 and compactness for a coproduct universe `w` independent of the Hom
-- universe (`FourierMukai/CategoricalPreliminaries/StacksBridges.lean`,
-- `FourierMukai/WeakApproximability/Gluing.lean`)
#print axioms FourierMukai.CategoricalPreliminaries.isCompactObject_iff_isCompactAb
#print axioms
    FourierMukai.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq
#print axioms FourierMukai.WeakApproximability.exists_nonneg_le_jStar_obj_of_isZeroDetecting
#print axioms FourierMukai.WeakApproximability.eventually_hom_biprod_shift_jShriek_eq_zero
-- GL26 Lemmas A.4 and A.6 over algebraic spaces
-- (`FourierMukai/WeakApproximability/AlgebraicSpace/Recollement.lean`)
-- LP26 Definition 5.3 and Proposition 5.8 (W.A.) over algebraic spaces
-- LP26 Corollary 1.2 over algebraic spaces
-- (`FourierMukai/WeakApproximability/AlgebraicSpace/Approximable.lean`)

-- LP26 Corollary 1.2, coherence for Noetherian `X`
-- (`FourierMukai/WeakApproximability/AlgebraicSpace/Coherence.lean`)

-- GL26 Lemmas 2.14, 2.15, 2.18, 3.2 (`FourierMukai/AlgebraicSpace/Conservative/`)
-- GL26 Lemmas 2.8, 2.9 (independence of the representative), 2.19
-- (`FourierMukai/AlgebraicSpace/Points/`)
#print axioms FourierMukai.AlgebraicSpace.DerivedNakayama.isZero_homology_extendScalars_iff
#print axioms FourierMukai.AlgebraicSpace.DerivedNakayama.fgHomology_obj₃
#print axioms FourierMukai.AlgebraicSpace.DerivedNakayama.isZero_of_isZero_tensor_iteratedSmulCone
#print axioms FourierMukai.AlgebraicSpace.DerivedNakayama.devissage_pow
#print axioms FourierMukai.AlgebraicSpace.DerivedNakayama.iteratedSmulCone_bounds
#print axioms
    FourierMukai.AlgebraicSpace.DerivedNakayama.isZero_of_isZero_extendScalars_residueField
#print axioms FourierMukai.AlgebraicSpace.DerivedNakayama.isZero_extendScalars_residueField_iff
-- GL26 §2.4, duality for spaces (`FourierMukai/Duality/`)
-- GL26 §2.2 internal Hom: Lemmas 2.10, 2.11, 2.16 (`FourierMukai/AlgebraicSpace/InternalHom/`;
-- naturality of 2.10 in `K` and `M`)
-- GL26 §5 quasi-perfect objects: Lemmas 5.3 (1), (2), 5.9 (`FourierMukai/RelativelyQuasiPerfect/`)
-- GL26 §2.3 functoriality on kernels: Lemmas 2.25, 2.26 (`FourierMukai/IntegralTransform/Kernels/`)
-- GL26 Lemma 5.4 (`lem:neeman2023cor5_10`), box products of compact generators
-- (`FourierMukai/RelativelyQuasiPerfect/BoxGeneration/`)
-- GL26 §3 (`sec:perfectness`): Lemmas 3.1 (`lem:23`), 3.3 (`lem:34`), Proposition 3.12
-- (`prop:perfectness`), the implications proved (`FourierMukai/Perfectness/`)
-- GL26 Lemmas 3.5, 3.7, 3.8 (`FourierMukai/Perfectness/Locality/`)
-- GL26 §6, second half: Lemmas 6.10, 6.12, 6.13, Proposition 6.8
-- GL26 Corollary 6.18, Theorem 1.5
-- (`FourierMukai/BaseChange/BoundedCoherent/{NoetherianBaseChange,BaseChangeCoherent}.lean`)
-- GL26 Proposition 12.8 (`FourierMukai/Openness/Locus/`), with its helpers in §5 and §6
-- GL26 §12 (`FourierMukai/Openness/`): transport along isomorphisms, iterated base change, Lemma
-- 12.2,
-- Corollaries 12.4, 12.5
-- Remark 2.7, the case of D_qc
-- Theorem 12.9, Theorem 1.2
-- Theorem 12.3: the loci as complements of images of supports
-- Corollary 12.5 (1), Fourier–Mukai partners
-- GL26 Appendix A (Lemmas A.1, A.2, A.3, A.7, A.8)
#print axioms FourierMukai.PreferredEquivalence.coprod_shiftTail_eq_gluedLe_of_recollement
#print axioms FourierMukai.PreferredEquivalence.glued_tStructure_of_recollement
-- GL26 Lemma A.8, the categorical steps
-- (`FourierMukai/PreferredEquivalence/GluingStandard.lean`):
#print axioms FourierMukai.PreferredEquivalence.le_jStar_of_le
#print axioms FourierMukai.PreferredEquivalence.le_gluedLe_of_le
#print axioms FourierMukai.PreferredEquivalence.gluedLe_le_le
#print axioms FourierMukai.PreferredEquivalence.tStructureEquivalent_of_gluedLe
#print axioms FourierMukai.PreferredEquivalence.shiftTail_eq_of_iso
#print axioms FourierMukai.PreferredEquivalence.iStarBiprodShiftIso
#print axioms FourierMukai.PreferredEquivalence.inPreferredClass_of_recollement
-- compactly generated `t`-structures for the coproduct universe of `D_qc`
-- (`FourierMukai/PreferredEquivalence/CompactTStructure.lean`):
#print axioms FourierMukai.PreferredEquivalence.exists_tStructure_le_zero_eq_coprod
#print axioms FourierMukai.PreferredEquivalence.ge_one_iff_of_le_zero_eq_coprod
-- GL26 Proposition 5.6, Lemmas 5.13, 5.14 (`FourierMukai/RelativelyQuasiPerfect/`)
-- GL26 Lemma 2.13 and Lemmas 7.19, 7.20, 7.21 over algebraic spaces (`FourierMukai/Mates/`)
-- GL26 Lemma 7.20 (1) ⟹ (3), pieces (`FourierMukai/Mates/`)
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_vert_comp_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_vert_comp_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_left_app_of_vert_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_app_congr
#print axioms
    FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_left_app_of_two_decompositions
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.rho_horiz_comp_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_horiz_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.theta_horiz_comp_app
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_horiz_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_of_isIso_app_pull_of_retract
-- GL26 Lemma 5.10 and Stacks 08J9
-- (`FourierMukai/RelativelyQuasiPerfect/DualRelativelyPerfect.lean`)
-- GL26 Proposition 5.12, part (II)
-- GL26 Proposition 5.16, the monoidal part
#print axioms FourierMukai.RelativelyQuasiPerfect.bijective_twistEvaluation
#print axioms FourierMukai.RelativelyQuasiPerfect.whiskerLeft_tensorLeftHomEquiv_twistEvaluation
#print axioms FourierMukai.RelativelyQuasiPerfect.bijective_pushEvaluation
#print axioms FourierMukai.RelativelyQuasiPerfect.whiskerRight_biduality_comp
#print axioms FourierMukai.RelativelyQuasiPerfect.isIso_biduality_of_isIso
#print axioms FourierMukai.RelativelyQuasiPerfect.pushPairing_braiding
#print axioms FourierMukai.RelativelyQuasiPerfect.map_biduality_comp
-- GL26 Lemma 10.2 on `D_qc` over algebraic spaces (`FourierMukai/Mates/MateRestrict.lean`,
-- `FourierMukai/BaseChange/MorphismOfAdjoints.lean`)
-- GL26 Lemma 2.13, `Δ`: `d_{f,g}`, `c_{f,g}` commute with the shifts
-- (`FourierMukai/Mates/ShiftLemmas.lean`, `FourierMukai/Mates/Delta.lean`)
-- GL26 Lemma 2.13, `Δ`, on `D_qc` (`FourierMukai/Mates/ShiftRestrict.lean`,
-- `FourierMukai/Mates/DeltaQc.lean`)
-- GL26 Lemma 2.13, monoidal: `D(𝒪_X)`, `D_qc(X)` symmetric monoidal, `Lf^*` monoidal
-- (`FourierMukai/Mates/Monoidal.lean`, `MonoidalRestrict.lean`, `MonoidalPull.lean`)
#print axioms FourierMukai.Mates.Functor.CommShift₂.ofPostcompInt
-- Lank 2026c, Proposition 1.4 (GL26 Lemma 7.20 (1) ⟹ (3)): `Ls^*` essentially dense for `s`
-- separated étale (`FourierMukai/Mates/SplitUnit.lean`, `ClopenSplit.lean`,
-- `EssentiallyDense.lean`)

-- GL26 §8, derived reflexivity
-- Perfect objects are dualizable (Stacks 0FPU); `Lf^*` symmetric monoidal (GL26 Lemma 2.13);
-- GL26 Proposition 5.12 for perfect `B`
#print axioms FourierMukai.RelativelyQuasiPerfect.projectionMapRight
#print axioms FourierMukai.RelativelyQuasiPerfect.projectionMapRight_naturality_left
#print axioms FourierMukai.RelativelyQuasiPerfect.projectionFormulaMap_eq
#print axioms FourierMukai.RelativelyQuasiPerfect.isIso_projectionFormulaMap
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparison
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparison_naturality
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparisonNatTrans
#print axioms FourierMukai.RelativelyQuasiPerfect.projectionMapRight_cap
#print axioms FourierMukai.RelativelyQuasiPerfect.pushTensorIso
#print axioms FourierMukai.RelativelyQuasiPerfect.pushTensorIso_inv_cap
#print axioms FourierMukai.RelativelyQuasiPerfect.homEquiv_symm_comp_tensorRightIsoInternalHom
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparisonHomEquiv
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparisonHomEquiv_eq
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparisonHomEquiv_naturality
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparisonHomEquiv_apply
#print axioms FourierMukai.RelativelyQuasiPerfect.isIso_tensorComparison
#print axioms FourierMukai.RelativelyQuasiPerfect.homEquiv_symm_tensorComparison
-- GL26 Lemma 9.1 (`FourierMukai/BaseChange/Adjoints/`)
-- GL26 Lemma 9.2, the morphism `θ_E` (`FourierMukai/BaseChange/Adjoints/RelativeDual.lean`)
-- GL26 Proposition 9.3, Lemma 9.5, Proposition 9.6, factorized
-- (`FourierMukai/BaseChange/Adjoints/Transform.lean`)
-- GL26 Corollary 9.4 (`FourierMukai/BaseChange/Adjoints/AdjointKernel.lean`)

-- GL26 Lemma 10.9 (`FourierMukai/Equivalence/{Generation,Induced}.lean`)
-- GL26 Propositions 10.5 and 10.12
-- (`FourierMukai/Equivalence/{Ascent,AdjointBaseChange}.lean`)

-- Closed points and field-valued points (`FourierMukai/AlgebraicSpace/Points/ClosedPoints.lean`)
#print axioms FourierMukai.AlgebraicSpace.exists_isClosedPt_of_isClosed
#print axioms FourierMukai.AlgebraicSpace.isQuasiAffineHom_of_isAffineHom
#print axioms FourierMukai.AlgebraicSpace.Representative.isQuasiAffineHom_hom
#print axioms FourierMukai.AlgebraicSpace.exists_common_representative

-- Stacks 07UB for `D^+_coh`, `D^b_coh` (used for GL26 Lemma 5.15;
-- `FourierMukai/AlgebraicSpace/Coherence/`)

-- GL26 §9: Lemma 9.2 statement, Propositions 9.3, 9.6 from it
#print axioms FourierMukai.BaseChange.isIso_of_whiskerRight_comp_eq
#print axioms FourierMukai.BaseChange.map_rightAdjointLaxMonoidal_μ_comp_counit
#print axioms FourierMukai.BaseChange.map_rightAdjointLaxMonoidal_ε_comp_counit
#print axioms FourierMukai.BaseChange.isMonoidal_mateEquiv
#print axioms FourierMukai.BaseChange.isMonoidal_conjugateEquiv
#print axioms FourierMukai.BaseChange.app_unit_comp_η_of_δ
#print axioms FourierMukai.BaseChange.isMonoidal_of_δ
#print axioms FourierMukai.BaseChange.pushPairing_eq_μ
#print axioms FourierMukai.BaseChange.bijective_whiskerRight_comp_iso
#print axioms FourierMukai.BaseChange.bijective_whiskerRight_whiskerLeft_comp
#print axioms FourierMukai.BaseChange.isIso_map_of_evaluation
#print axioms FourierMukai.BaseChange.map_contraction_comp
#print axioms FourierMukai.BaseChange.twistEvaluation_map
#print axioms FourierMukai.BaseChange.isIso_map_whiskerRight_of_isIso_map
#print axioms FourierMukai.BaseChange.mateEquiv_inv_trace
#print axioms FourierMukai.BaseChange.isIso_map_of_mates
#print axioms FourierMukai.BaseChange.bijective_map_evaluation
#print axioms FourierMukai.Examples.Elliptic.IsEllipticFibration
#print axioms FourierMukai.Examples.Elliptic.fibreIsScheme_isGenusOneCurve_iff
#print axioms FourierMukai.Examples.Elliptic.isEllipticFibration_iff
#print axioms FourierMukai.Examples.Elliptic.nonempty_shift_obj₃_iso_single_kernel
#print axioms FourierMukai.Examples.Elliptic.geometricallyConnected_of_geometricallyIrreducible
#print axioms FourierMukai.Examples.Elliptic.IsGenusOneCurve.isIso_globalSections
#print axioms FourierMukai.Examples.Elliptic.IsGenusOneCurve.isIntegral
#print axioms FourierMukai.Examples.Elliptic.isProper_of_isPullback
#print axioms FourierMukai.Examples.Elliptic.IsGenusOneCurve.of_isPullback
#print axioms FourierMukai.Examples.Elliptic.isGorensteinLocalRing_stalk_baseChange
#print axioms FourierMukai.Examples.Elliptic.isProper_yoneda_map_iff
#print axioms FourierMukai.Examples.Elliptic.isProper_of_fibre
#print axioms FourierMukai.Examples.Elliptic.IsEllipticFibration.exists_fibre
#print axioms FourierMukai.Examples.Elliptic.isGorenstein_of_fibre
-- GL26 Remark 2.6 (`FourierMukai/Invariance/`), and its statement

-- GL26 Definition C.3 (`FourierMukai/IntegralTransform/Kernels/Induced.lean`)
#print axioms FourierMukai.Examples.Elliptic.adjunctionEvaluationData
#print axioms FourierMukai.Examples.Elliptic.existsUnique_desc_of_isColimit
#print axioms FourierMukai.Examples.Elliptic.finite_of_adjunction
#print axioms FourierMukai.Examples.Elliptic.bounded_of_adjunction
#print axioms FourierMukai.Examples.Elliptic.res_distinguished

-- GL26 Proposition 5.12, naturality in `G`
#print axioms FourierMukai.RelativelyQuasiPerfect.internalHomStrength_naturality_right
#print axioms FourierMukai.RelativelyQuasiPerfect.comparison_naturality_right
#print axioms FourierMukai.RelativelyQuasiPerfect.tensorComparison_naturality_left
-- AxiomMath, the canonical map of Stacks 06YU commutes with the shifts in each variable
#print axioms CochainComplex.KFlatBifunctor.toTensorSecond_commShift
#print axioms CochainComplex.KFlatBifunctor.toTensorFirst_commShift
#print axioms FourierMukai.AlgebraicSpace.genCoaisle
#print axioms FourierMukai.AlgebraicSpace.DetectsBelowUniformly
#print axioms FourierMukai.AlgebraicSpace.eq_zero_of_shift
#print axioms FourierMukai.AlgebraicSpace.tStructureEquivalent_of_detectsBelowUniformly
#print axioms FourierMukai.AlgebraicSpace.bndFrom
#print axioms FourierMukai.AlgebraicSpace.triangEnvelope_le_bndFrom
#print axioms FourierMukai.AlgebraicSpace.detectsBelowUniformly_of_mem_triangEnvelope
#print axioms FourierMukai.BaseChange.canonical_iso_comp_id
#print axioms FourierMukai.BaseChange.pullPushData
#print axioms
    FourierMukai.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ
#print axioms
    FourierMukai.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.isIso_theta_vert_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.beta_vert_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.inv_theta_horiz_comp
#print axioms FourierMukai.CategoricalPreliminaries.PullPushData.beta_horiz_comp
#print axioms FourierMukai.Mates.resAdj
#print axioms FourierMukai.Mates.isIso_resTwoCell_iff
#print axioms FourierMukai.Mates.mateEquiv_resTwoCell
#print axioms FourierMukai.Mates.commShift_of_whiskerLeft_essSurj
#print axioms FourierMukai.Mates.commShift_of_isLeftDerivedFunctor
#print axioms FourierMukai.Mates.commShift_whiskerRight_comp_whiskerLeft_comp_whiskerRight
#print axioms FourierMukai.Mates.commShift_conjugateEquiv
#print axioms FourierMukai.Mates.commShift_mapHomotopyCategory
#print axioms FourierMukai.Mates.commShift_mapHomotopyCategoryId
#print axioms FourierMukai.Mates.commShift_mapHomotopyCategoryCompIso
#print axioms FourierMukai.Mates.commShift_res_to_comp
#print axioms FourierMukai.Mates.commShift_res_to_id
#print axioms FourierMukai.Mates.commShift_res_unit
#print axioms FourierMukai.Mates.liftMonoidal
#print axioms FourierMukai.Mates.liftMonoidal_μ_hom
#print axioms FourierMukai.Mates.liftBraided
-- AxiomMath, the derived tensor data: the compatibility with shifts and its transports
#print axioms CategoryTheory.Localization.commShift₂Int_of_lifting₂
#print axioms Stacks.SheafOfModules.toTensorCurried_commShift₂Int
#print axioms CochainComplex.DerivedTensor.comparison_commShift_left_of_iso
#print axioms CochainComplex.DerivedTensor.comparison_commShift_right_of_iso
#print axioms FourierMukai.AlgebraicSpace.exists_isClosedPt_mem_closure
-- Weak approximability of `D_{V(I)}(A)` (`FourierMukai/WeakApproximability/Affine/`)
#print axioms FourierMukai.CategoricalPreliminaries.isClosedUnderColimitsOfShape_coreflective
#print axioms
    FourierMukai.WeakApproximability.Affine.preservesColimitsOfShape_ι_derivedPowerTorsionProperty
-- The derived category of a ring (`FourierMukai/WeakApproximability/Affine/`)
#print axioms FourierMukai.WeakApproximability.Affine.isZeroDetecting_singleFunctor_regularModule
#print axioms FourierMukai.WeakApproximability.Affine.singleFunctor_regularModule_mem_le_zero
#print axioms FourierMukai.WeakApproximability.Affine.singleFunctor_regularModule_hom_eq_zero
#print axioms FourierMukai.WeakApproximability.Affine.eventuallyHomZero_singleFunctor_regularModule
#print axioms FourierMukai.WeakApproximability.Affine.hasCoproducts_derivedCategory
#print axioms FourierMukai.WeakApproximability.Affine.isCompactAb_singleFunctor_regularModule
#print axioms FourierMukai.WeakApproximability.Affine.isCompactAb_iff_isPerfect
#print axioms FourierMukai.WeakApproximability.Affine.le_zero_eq_coprod_shiftTail_regularModule
#print axioms FourierMukai.WeakApproximability.Affine.exists_approximation_triangle
#print axioms FourierMukai.WeakApproximability.Affine.compactHomZeroAtTop
#print axioms FourierMukai.WeakApproximability.Affine.weakApproximationData
#print axioms FourierMukai.WeakApproximability.Affine.isWeaklyApproximable_derivedCategory
#print axioms FourierMukai.WeakApproximability.Affine.inPreferredClass_tStructure
-- `D_QCoh(𝒪_X)` at the spelling `X.Modules` (`FourierMukai/ForStacks/AlgebraicGeometry/`)
#print axioms
    Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isTriangulated_derivedCategoryB_modules
#print axioms
    Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isClosedUnderIsomorphisms_derivedCategoryB_modules
-- the modules of the small étale ringed topos (`FourierMukai/ForStacks/AlgebraicGeometry/Spaces/`)
#print axioms AlgebraicGeometry.Space.sheafOfModules_ringedToposStructureRingSheaf
-- `D_{V(I)}(A)` (`FourierMukai/ForStacks/`), its standard `t`-structure and its coreflectivity
#print axioms Dualizing.isStableUnderRetracts_derivedPowerTorsionProperty
#print axioms
    FourierMukai.WeakApproximability.Affine.hasInducedTStructure_derivedPowerTorsionProperty
#print axioms FourierMukai.WeakApproximability.Affine.instCoreflectiveιDerivedPowerTorsionProperty
-- Transport of span transforms (`FourierMukai/IntegralTransform/Transport.lean`)
#print axioms FourierMukai.IntegralTransform.pullEquivOfIsIso
#print axioms FourierMukai.IntegralTransform.instIsIsoUnitPullPushAdj
#print axioms FourierMukai.IntegralTransform.pullPushIsoOfIsIso
#print axioms FourierMukai.IntegralTransform.pullTensorRightIso
#print axioms FourierMukai.IntegralTransform.spanTransformPullIso
#print axioms FourierMukai.IntegralTransform.spanTransformIsoTransformOverSymm
-- Smooth morphisms of algebraic spaces tested on points, [GL26b] §5
-- (`FourierMukai/AlgebraicSpace/Smooth.lean`)
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_pullback_snd
#print axioms FourierMukai.AlgebraicSpace.isRegularSpace_of_isSmoothHom
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_pullback_snd_comp_iff
#print axioms FourierMukai.AlgebraicSpace.exists_etale_chart_pullback
#print axioms FourierMukai.AlgebraicSpace.exists_chart_pullback_hom
#print axioms FourierMukai.AlgebraicSpace.smooth_fiberToSpecResidueField_of_forall_representative
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_of_forall_representative
#print axioms FourierMukai.AlgebraicSpace.smooth_of_smooth_of_common_representative
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_tfae
#print axioms FourierMukai.AlgebraicSpace.isRegular_pullback_of_isRegularSpace_pullback
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_of_forall_isRegularSpace_pullback
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback
#print axioms FourierMukai.AlgebraicSpace.isSmoothHom_id
#print axioms FourierMukai.AlgebraicSpace.isFlatHom_id
#print axioms FourierMukai.AlgebraicSpace.isLocallyOfFinitePresentationHom_id
#print axioms FourierMukai.AlgebraicSpace.isRegularSpace_fieldSpace
-- The regular locus of algebraic spaces and the site's local rings, [GL26b] §5
-- (`FourierMukai/AlgebraicSpace/Regular.lean`, `FourierMukai/ForStacks/AlgebraicGeometry/Size/`)
#print axioms AlgebraicGeometry.BigFppfSite.contains_spec_of_cardinalMk_le
#print axioms AlgebraicGeometry.BigFppfSite.contains_spec_residueField
#print axioms FourierMukai.AlgebraicSpace.isDecentSpace_of_isNoetherianSpace
#print axioms IsLocalization.AtPrime.isRegularLocalRing
#print axioms AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_of_specializes
#print axioms FourierMukai.AlgebraicSpace.isRegularAt_of_specializes
#print axioms FourierMukai.AlgebraicSpace.isRegularSpace_iff_forall_isRegularAt
#print axioms FourierMukai.AlgebraicSpace.isRegularSpace_iff_forall_isClosedPt
-- Thick envelopes along triangulated functors (`FourierMukai/ForStacks/CategoryTheory/`)
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_map_le
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_singleton_biprod

-- Lan26l, Notation 4.1 and Lemma 4.2: the tensor product over the right action, its unit, the
-- operators of the self-extensions of the diagonal bimodule and the graded module they give.
#print axioms CochainComplex.DerivedTensor.instLinearFlipObjCanonicalDerivedTensorProductFunctor
#print axioms FourierMukai.CompleteIntersection.bimoduleTensor
#print axioms FourierMukai.CompleteIntersection.instCommShift₂IntBimoduleTensor
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorDiagonalIso
#print axioms FourierMukai.CompleteIntersection.instCommShiftBimoduleTensorDiagonalIsoHom
#print axioms FourierMukai.CompleteIntersection.diagonalExtOperator
#print axioms FourierMukai.CompleteIntersection.diagonalExtOperator_comm
#print axioms FourierMukai.CompleteIntersection.includeRight_smul_ext_diagonalModule
#print axioms FourierMukai.CompleteIntersection.diagonalExtSMul
#print axioms FourierMukai.CompleteIntersection.diagonalExtSMul_comm
#print axioms FourierMukai.CompleteIntersection.instModuleSymmetricAlgebraExt
#print axioms FourierMukai.CompleteIntersection.ι_smul_of_diagonalExt
#print axioms FourierMukai.CompleteIntersection.gradedSMul_symmetricAlgebraExt
#print axioms FourierMukai.CompleteIntersection.eq_instModuleSymmetricAlgebraExt
#print axioms FourierMukai.CompleteIntersection.free_diagonalBarResolution_X
#print axioms FourierMukai.CompleteIntersection.diagonalBarResolutionXIso
#print axioms FourierMukai.CompleteIntersection.barTermEquiv_barD
#print axioms FourierMukai.CompleteIntersection.tmul_smul_tprod
#print axioms FourierMukai.CompleteIntersection.extendDiagonalBarResolutionXIso
#print axioms FourierMukai.CompleteIntersection.extensionBarResolutionXIso
#print axioms FourierMukai.CompleteIntersection.free_extensionBarResolution_X
#print axioms FourierMukai.CompleteIntersection.outerTensorBimoduleEquiv_tmul_smul
#print axioms FourierMukai.CompleteIntersection.extendTensorPowerBimoduleMapIso_hom_mk

-- Lan26l, Remark 4.3: the two-sided bar resolution, the base change of the diagonal bimodule
-- and its cohomology in degree zero.
#print axioms FourierMukai.CompleteIntersection.diagonalBarResolution
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChange
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeIsoBarComplex
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeHomologyZeroIso
#print axioms FourierMukai.CompleteIntersection.extensionBarResolution
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeHomologyIsoTor
#print axioms FourierMukai.CompleteIntersection.d_mk_barTwo_left
#print axioms FourierMukai.CompleteIntersection.d_mk_barTwo_right
#print axioms FourierMukai.CompleteIntersection.cotangentToHomology
#print axioms FourierMukai.CompleteIntersection.homologyOneToCotangent_bijective
#print axioms FourierMukai.CompleteIntersection.homologyOneToCotangent_class
#print axioms FourierMukai.CompleteIntersection.instIsIsoCotangentToHomology
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeHomologyNegOneIso
#print axioms FourierMukai.CompleteIntersection.conormalTruncationTriangle_distinguished
#print axioms FourierMukai.CompleteIntersection.conormalConnectingHom
#print axioms FourierMukai.CompleteIntersection.conormalExtClass
#print axioms FourierMukai.CompleteIntersection.diagonalBarObjMap_barOne
#print axioms FourierMukai.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap
#print axioms FourierMukai.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap_zero
#print axioms FourierMukai.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap_negOne
#print axioms FourierMukai.CompleteIntersection.conormalConnectingHom_comp_map
#print axioms FourierMukai.CompleteIntersection.conormalConnectingHom_comp_squareMap
#print axioms FourierMukai.CompleteIntersection.hypersurfaceResolution
#print axioms FourierMukai.CompleteIntersection.isGE_diagonalBaseChange
#print axioms Algebra.Extension.equivCotangent
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeRestrictIso
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeRestrictRightIso
#print axioms FourierMukai.CompleteIntersection.exists_barComplex_twoActions
#print axioms FourierMukai.CompleteIntersection.exact_torOne_kerTensorToRing
#print axioms FourierMukai.CompleteIntersection.torOneSquareMap_class
#print axioms FourierMukai.CompleteIntersection.homologyIsoTor_diagonalBaseChangeSquareMap
#print axioms FourierMukai.CompleteIntersection.torOneKerTensorIso_torOneSquareMap
#print axioms FourierMukai.CompleteIntersection.kerTensorCotangentIso_kerTensorSquareMap
#print axioms FourierMukai.CompleteIntersection.kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor
#print axioms FourierMukai.CompleteIntersection.homologyπ_eq_of_iCycles_eq
#print axioms FourierMukai.CompleteIntersection.hypersurfaceTriangle_distinguished
#print axioms FourierMukai.CompleteIntersection.hypersurfaceTriangle_mor₃
#print axioms FourierMukai.CompleteIntersection.hypersurfaceTensorTriangle_distinguished
#print axioms FourierMukai.CompleteIntersection.hypersurfaceTensorTriangle_mor₃
#print axioms CochainComplex.DerivedExtensionScalars.extensionIsoOfKFlat_hom_comp_counit
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorComplexIso_hom_naturality
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorComplexIso_hom_comp_diagonal
#print axioms CochainComplex.ExtendScalars.tensorOverIsoRestrictTensor
#print axioms FourierMukai.CompleteIntersection.isIso_bimoduleTensorToRightTensor_app_app
#print axioms CategoryTheory.ProjectiveResolution.homologyMap_mapAugmentation
#print axioms FourierMukai.CompleteIntersection.hypersurfaceTriangle_mor₂
#print axioms CochainComplex.ExtendScalars.extendScalarsMonoidalIso_inv_f_mk
#print axioms CochainComplex.ExtendScalars.extendRestrictTensorIso_hom_naturality
#print axioms CochainComplex.ExtendScalars.extendRestrictTensorIso_hom_f_mk
#print axioms CochainComplex.ExtendScalars.isIso_restrictTensorTranspose_single
#print axioms CochainComplex.ExtendScalars.quasiIso_restrictTensorMap
#print axioms CochainComplex.ExtendScalars.kFlat_restrictTensor
#print axioms FourierMukai.CompleteIntersection.kFlat_extensionBarTensor
#print axioms FourierMukai.CompleteIntersection.quasiIso_extensionBarTensorAugmentation
#print axioms FourierMukai.CompleteIntersection.homEquiv_symm_extensionBarTensorAugmentation
#print axioms CochainComplex.ExtendScalars.derivedExtendRestrictTensorIso
#print axioms CochainComplex.ExtendScalars.derivedExtendRestrictTensorIso_comparison
#print axioms FourierMukai.CompleteIntersection.selfTensorAssocIso
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeTensorIso
#print axioms FourierMukai.CompleteIntersection.exists_iso_diagonalBaseChange_tensor
#print axioms FourierMukai.CompleteIntersection.exists_distinguished_counit
#print axioms FourierMukai.CompleteIntersection.exact_diagonalExtSMul_shiftedHomMap
#print axioms CochainComplex.ExtendScalars.restrictTensor_hom_ext
#print axioms CochainComplex.ExtendScalars.restrictTensorChangeNatIso
#print axioms CochainComplex.ExtendScalars.restrictTensorAssocNatIso
#print axioms CochainComplex.ExtendScalars.isIso_derivedRestrictTensorComparison_app_app
#print axioms CochainComplex.ExtendScalars.isIso_derivedBimoduleCompComparison_app_app
#print axioms CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso
#print axioms CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso_comparison
#print axioms CochainComplex.DerivedExtensionScalars.isIso_extendScalarsComparison_app
#print axioms FourierMukai.CompleteIntersection.isPushout_tripleTensor
#print axioms CochainComplex.ExtendScalars.restrictTensorLeftActionIso_hom_f_mk
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorToComplex
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorAssocIsoLeftHom
#print axioms FourierMukai.CompleteIntersection.bimoduleCompositionComplexIso
#print axioms FourierMukai.CompleteIntersection.algebraTensorAssocIso
#print axioms FourierMukai.CompleteIntersection.instCommShiftAlgebraTensorAssocIsoLeftHom
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorAssocIso
#print axioms CochainComplex.ExtendScalars.restrictTensorAssocIso_hom_comp_unit
#print axioms CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso_hom_comp_unit
#print axioms FourierMukai.CompleteIntersection.bimoduleCompositionUnitIso
#print axioms FourierMukai.CompleteIntersection.algebraTensorAssocIso_hom_comp_unit
#print axioms CochainComplex.ExtendScalars.extendRetractComplexIso_hom_f_mk
#print axioms CochainComplex.DerivedExtensionScalars.instCommShiftRestrictAdjunction
#print axioms FourierMukai.CompleteIntersection.isPushout_tensorSquareMap
#print axioms FourierMukai.CompleteIntersection.instIsIsoDiagonalExtendHom
#print axioms CochainComplex.ExtendScalars.derivedBimoduleCompExtendIso_hom_app_comp_comparison
#print axioms FourierMukai.CompleteIntersection.leftTensorIso
#print axioms FourierMukai.CompleteIntersection.rightTensorIso
#print axioms FourierMukai.CompleteIntersection.bimoduleExtendIsoTwoSidedTensor
#print axioms FourierMukai.CompleteIntersection.instIsIsoTwoSidedLocalizationDiagonalShift
#print axioms CochainComplex.KFlatBifunctor.commShift_of_comp_eq_of_kFlat
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedExtendRestrictTensorIsoHom
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorChangeRightIsoHom
#print axioms StacksDraft.DerivedExtensionScalarsComp.instCommShiftDerivedExtensionScalarsCompIsoHom
#print axioms CochainComplex.DerivedExtensionScalars.isIso_unit_app_retractComplex
#print axioms FourierMukai.CompleteIntersection.twoSidedAssociator
#print axioms FourierMukai.CompleteIntersection.instCommShiftTwoSidedLocalization
#print axioms FourierMukai.CompleteIntersection.localizedMorphism_eq
#print axioms FourierMukai.CompleteIntersection.extendScalars_map_diagonalOperator_localizedMorphism
#print axioms CochainComplex.ExtendScalars.instCommShiftRestrictTensorChangeNatIsoHom
#print axioms DerivedCategory.liftNatIso
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorComplexNatIso
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorChangeIso
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorUnit_eq_unit
#print axioms FourierMukai.CompleteIntersection.map_diagonalOperator_comp_commShiftIso
#print axioms FourierMukai.CompleteIntersection.map_diagonalExtOperator_conormalExtClass
#print axioms IsRegularRing.exists_forall_hasProjectiveDimensionLE
#print axioms StacksDraft.Perfect.isPerfect_of_isRegularRing
#print axioms StacksDraft.Perfect.exists_iso_Q_obj_of_isField
#print axioms StacksDraft.Perfect.finite_directSum_hom_of_isRegularRing
#print axioms DerivedCategory.isIso_homologyFunctor_map_truncLEι_app
#print axioms DerivedCategory.twoStepTriangle_distinguished
#print axioms DerivedCategory.homologyTruncGEIso_inv_naturality
#print axioms DerivedCategory.twoStepConnectingHom_naturality
#print axioms FourierMukai.CompleteIntersection.conormalExtClass_comp_map
#print axioms Algebra.Extension.conormalBasis_coord_conormalClass
#print axioms DerivedCategory.derivedCategoryBBounded_restrictScalars
#print axioms FourierMukai.CompleteIntersection.exists_finset_span_ext_eq_top
#print axioms FourierMukai.CompleteIntersection.exists_finite_mvPolynomial_ext
#print axioms FourierMukai.CompleteIntersection.gradedSMul_extModuleOfClasses
#print axioms FourierMukai.CompleteIntersection.exists_exact_diagonalExtSMul_quotientXSq
#print axioms FourierMukai.CompleteIntersection.exists_finite_mvPolynomial_ext_quotientXSq
#print axioms FourierMukai.CompleteIntersection.exists_map_diagonalExtOperator_eq_twoVariables
#print axioms FourierMukai.CompleteIntersection.exists_finset_span_ext_eq_top_twoVariables
#print axioms FourierMukai.CompleteIntersection.exists_kFlat_bimoduleTensorUnit_comp_map
#print axioms FourierMukai.CompleteIntersection.bimoduleTensorChangeIso_hom_app_comp_commShiftIso
#print axioms CategoryTheory.Functor.mapDerivedCategory_map_eq_zero_of_projective
#print axioms FourierMukai.CompleteIntersection.restrictScalars_map_conormalConnectingHom
#print axioms FourierMukai.CompleteIntersection.subsingleton_ext_two_cotangent
#print axioms FourierMukai.CompleteIntersection.exists_section_conormalTruncationTriangle
-- (`FourierMukai/CompleteIntersection/ConormalTriangleCharacterization.lean`):
#print axioms FourierMukai.CompleteIntersection.homologyFunctor_map_conormalTruncationTriangle_mor₁
#print axioms FourierMukai.CompleteIntersection.homologyFunctor_map_conormalTruncationTriangle_mor₂
#print axioms FourierMukai.CompleteIntersection.exists_barComplex_conormalTruncationTriangle
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeHomologyIsoTor_hom_tmul_smul
#print axioms StacksDraft.Perfect.exists_hasProjectiveDimensionLT_of_isPerfectModule
#print axioms FourierMukai.CompleteIntersection.isPerfect_diagonal_of_conormalConnectingHom_eq_zero
#print axioms FourierMukai.CompleteIntersection.conormalConnectingHom_quotientXSq_ne_zero
#print axioms CategoryTheory.Functor.exists_section_twoStepTriangle_of_iso_mapDerivedCategory
#print axioms FourierMukai.CompleteIntersection.not_essImage_diagonalBaseChangeTruncGE_quotientXSq
#print axioms CategoryTheory.Functor.twoStepConnectingHom_naturality
#print axioms CategoryTheory.Functor.homologyFunctor_map_extendToMapDerivedCategory
#print axioms DerivedCategory.instCommShiftBifunctorTransportIsoHom
#print axioms DerivedCategory.bifunctorTransportIso_naturality
#print axioms DerivedCategory.commShift_bifunctorTransportRight
#print axioms DerivedCategory.instCommShiftRightDerivedSquareIsoHom

-- adjoints of the inclusion of the kernel of an exact functor
#print axioms CategoryTheory.Adjunction.isLeftAdjoint_of_essImage_eq_kernel
#print axioms CategoryTheory.Adjunction.isLeftAdjoint_of_essImage_eq_kernel_of_adjunction
-- `FourierMukai/ForStacks/RingTheory/Koszul/DerivedKoszul.lean`
#print axioms Stacks.Koszul.Truncation.isIPowerTorsion_homology_derivedKoszul
#print axioms Stacks.Koszul.Truncation.derivedKoszul_pow_mem
-- `FourierMukai/ForStacks/Algebra/Homology/StupidTruncation.lean`
#print axioms CochainComplex.isColimitStupidTruncCocone
#print axioms IsLocalRing.not_hasProjectiveDimensionLT_of_range_le_smul_top
#print axioms Module.Basis.not_hasProjectiveDimensionLT_quotient_span_singleton
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeIsoDouble
#print axioms FourierMukai.CompleteIntersection.diagonalBaseChangeQuotientXSqIso
#print axioms FourierMukai.CompleteIntersection.isPerfect_diagonalBaseChange_quotientXSq
#print axioms FourierMukai.CompleteIntersection.exists_algEquiv_tensor_quotientXSq
#print axioms FourierMukai.CompleteIntersection.exists_minimalResolution_of_ker_eq_span_X_sq
-- `FourierMukai/WeakApproximability/Affine/ModuleDerivedCategory.lean`
#print axioms FourierMukai.WeakApproximability.Affine.exists_isLE_and_hom_eq_zero_of_isPerfect
#print axioms FourierMukai.WeakApproximability.Affine.isCompactAb_of_isPerfect
-- `FourierMukai/WeakApproximability/Affine/SupportedApproximation.lean`
#print axioms FourierMukai.WeakApproximability.Affine.isCompactAb_supportedKoszul
#print axioms FourierMukai.WeakApproximability.Affine.isZeroDetecting_supportedKoszul
#print axioms FourierMukai.WeakApproximability.Affine.exists_supportedKoszul_mem_le_and_hom_eq_zero
#print axioms FourierMukai.WeakApproximability.Affine.exists_derivedKoszul_pow_factorization
#print axioms FourierMukai.WeakApproximability.Affine.exists_factorization_sigmaDesc
#print axioms FourierMukai.WeakApproximability.Affine.exists_h0_epi_supportedKoszul
#print axioms FourierMukai.WeakApproximability.Affine.exists_weakApproximationData_supportedKoszul
-- `FourierMukai/WeakApproximability/Affine/SupportedTStructure.lean`
#print axioms FourierMukai.WeakApproximability.Affine.exists_supported_triangle_of_h0_epi
#print axioms FourierMukai.WeakApproximability.Affine.powerTorsionStandardTStructure
-- `FourierMukai/WeakApproximability/CoprodOfComplexes.lean`
#print axioms FourierMukai.WeakApproximability.coprod_Q_stupidTrunc
#print axioms FourierMukai.WeakApproximability.coprod_Q_coproductComplex
#print axioms FourierMukai.WeakApproximability.coprod_Q_pt_of_telescope
#print axioms FourierMukai.WeakApproximability.coprod_Q_obj_projective_of_isStrictlyLE_zero
-- `FourierMukai/WeakApproximability/CoreflectiveSubcategory.lean`
#print axioms FourierMukai.WeakApproximability.coprod_le_of_coreflective
#print axioms FourierMukai.WeakApproximability.coprod_inverseImage_ι
#print axioms FourierMukai.WeakApproximability.inverseImage_ι_shiftInterval
#print axioms FourierMukai.WeakApproximability.homZeroLeft_shift_obj
-- `FourierMukai/WeakApproximability/Affine/SupportedWeakApproximability.lean`
#print axioms FourierMukai.WeakApproximability.Affine.exists_weakApproximationData_of_fg

-- Separatedness of quasi-affine morphisms; Gorenstein morphisms on étale charts
#print axioms FourierMukai.AlgebraicSpace.IsQuasiAffineHom.isSeparated
#print axioms AlgebraicGeometry.Space.isGorenstein_iff_forall_isGorensteinAt_of_charts
-- a cohomologically bounded below object lies in D^+
-- (`FourierMukai/ForStacks/Algebra/Homology/DerivedCategory/BoundedBelow.lean`):
#print axioms DerivedCategoryB.plus_of_isBoundedBelow
-- Depth and dimension of the local rings of an algebraic space ([Lan26k, 3.3, 3.4])
#print axioms AlgebraicGeometry.Space.localRingDepth
#print axioms AlgebraicGeometry.Space.depth_stalk_eq_and_ringKrullDim_stalk_eq
#print axioms AlgebraicGeometry.Space.localRingDepth_eq_of_chartPoint
#print axioms AlgebraicGeometry.Space.localRingDepth_ne_top
-- Lan26k Section 2 (`AlgebraicSpace/Dimension/`):
#print axioms FourierMukai.AlgebraicSpace.isClosed_singleton_of_chartPoint
#print axioms FourierMukai.AlgebraicSpace.isGreatest_dimensionAtPoint_yonedaSpace
#print axioms FourierMukai.AlgebraicSpace.isEquidimensional_yonedaSpace_iff
#print axioms FourierMukai.AlgebraicSpace.isEquidimensional_iff_of_isDecentSpace
#print axioms FourierMukai.AlgebraicSpace.topologicalKrullDim_le_dimension
#print axioms FourierMukai.AlgebraicSpace.topologicalKrullDim_eq_dimension_of_surjective
#print axioms FourierMukai.AlgebraicSpace.isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint
#print axioms FourierMukai.AlgebraicSpace.exists_isClosedPt_and_ringKrullDim_stalk_eq
#print axioms FourierMukai.AlgebraicSpace.isDecentSpace_and_isLocallyOfFiniteType
-- Lan26k 6.1 to 6.4 (`AlgebraicSpace/CohenMacaulay/`):
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulayAt_iff_of_chartPoint
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulayAt_iff_hasPropertyAtPoint
#print axioms FourierMukai.AlgebraicSpace.isOpen_isCohenMacaulayAt
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulay_iff_forall_isClosedPt
#print axioms FourierMukai.AlgebraicSpace.isGreatest_localRingDepth_dimension
-- Lan26k Lemmas 6.13 and 6.14 (`AlgebraicSpace/CohenMacaulay/Equidimensional.lean`):
#print axioms FourierMukai.AlgebraicSpace.dimension_eq_and_isEquidimensional
#print axioms FourierMukai.AlgebraicSpace.isEquidimensional_of_isCohenMacaulay
-- Cohen–Macaulay spaces and depths at closed points, étale locality, open immersions on points
-- ([Lan26k, Proposition 6.15, proof])
#print axioms FourierMukai.AlgebraicSpace.localRingDimension_eq_dimensionAtPoint_of_isClosedPt
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulay_and_isEquidimensional_iff
#print axioms FourierMukai.AlgebraicSpace.localRingDepth_ptsMap_of_isEtale
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulayAt_ptsMap_iff_of_isEtale
#print axioms FourierMukai.AlgebraicSpace.isOpenEmbedding_ptsMap_of_isOpenImmersion
#print axioms FourierMukai.AlgebraicSpace.connectedSpace_pts_of_range_ptsMap_eq
-- Dimension and Cohen–Macaulayness along flat morphisms ([Lan26k, Corollary 1.4 (4), (5), proof])
#print axioms AlgebraicGeometry.topologicalKrullDim_eq_iSup_add_topologicalKrullDim_fiber_of_flat
#print axioms AlgebraicGeometry.isMaximalCohenMacaulay_stalk_iff_of_flat
#print axioms AlgebraicGeometry.forall_isMaximalCohenMacaulay_stalk_iff_of_flat
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulay_iff_forall_stalk
#print axioms FourierMukai.AlgebraicSpace.exists_chart_and_forall_fibre_chart
#print axioms FourierMukai.AlgebraicSpace.dimension_eq_iSup_add_dimension_fibre
#print axioms FourierMukai.AlgebraicSpace.isCohenMacaulay_iff_forall_fibre

-- [GL26, Lemma 2.13]: the canonical isomorphism of Stacks 0D6E
-- (`FourierMukai/BaseChange/PushComp.lean`,
-- `PullPush.lean`)
#print axioms FourierMukai.BaseChange.canonicalPushComp
#print axioms FourierMukai.BaseChange.conjugateEquiv_pullComp_hom
#print axioms FourierMukai.BaseChange.canonicalPushComp_assoc
#print axioms FourierMukai.BaseChange.pullPseudofunctor_pushComp

-- Exact functors and adjunctions on Verdier quotients
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/VerdierQuotientAdjunction.lean`)
#print axioms CategoryTheory.ObjectProperty.trW_iff_isIso_map
#print axioms CategoryTheory.Functor.isTriangulated_mapVerdierQuotient
#print axioms CategoryTheory.Adjunction.mapVerdierQuotient
#print axioms CategoryTheory.Adjunction.mapVerdierQuotient_unit_app
#print axioms CategoryTheory.Adjunction.mapVerdierQuotient_counit_app
#print axioms CategoryTheory.Adjunction.full_and_faithful_mapVerdierQuotient_iff
#print axioms CategoryTheory.Adjunction.full_and_faithful_mapVerdierQuotient_rightAdjoint_iff

-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/VerdierQuotientFullyFaithful.lean`)
#print axioms CategoryTheory.Functor.exists_trW_map_comp_eq
#print axioms CategoryTheory.Functor.full_and_faithful_of_exists_fac
#print axioms CategoryTheory.Adjunction.isTriangulated_and_isStableUnderRetracts_coneMem_unit
#print axioms CategoryTheory.Adjunction.isTriangulated_and_isStableUnderRetracts_coneMem_counit

-- Quasi-excellent schemes
-- (`FourierMukai/ForStacks/AlgebraicGeometry/Properties/QuasiExcellentEtale.lean`)
#print axioms IsGRing.of_faithfullyFlat_of_etale
#print axioms AlgebraicGeometry.Scheme.IsJ2.of_etale_of_surjective
#print axioms AlgebraicGeometry.isLocal_isQuasiExcellentScheme_etale
#print axioms CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff
-- Cohen–Macaulay spaces and depths at closed points, étale locality, open immersions on points
-- ([Lan26k, Proposition 6.15, proof])
-- [GL26, Lemma 2.13]: the canonical isomorphism of Stacks 0D6E
-- (`FourierMukai/BaseChange/PushComp.lean`,
-- `PullPush.lean`)

-- [Lan26m] direct images along a proper morphism
-- (`FourierMukai/AlgebraicSpace/Birational/Defs.lean`):
#print axioms FourierMukai.AlgebraicSpace.IsBirationalHom
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/VerdierQuotientLift.lean`):
#print axioms CategoryTheory.ObjectProperty.isZero_obj_of_isLocalization_trW
#print axioms CategoryTheory.ObjectProperty.map_eq_zero_iff_exists_fac
#print axioms CategoryTheory.ObjectProperty.bijective_whiskerLeft
#print axioms CategoryTheory.Functor.isInvertedBy_trW_of_le_kernel
#print axioms CategoryTheory.Functor.liftVerdierQuotient
#print axioms CategoryTheory.Functor.liftVerdierQuotientIso
#print axioms CategoryTheory.Functor.existsUnique_iso_liftVerdierQuotient
#print axioms CategoryTheory.Functor.existsUnique_trW_Q_comp_eq
#print axioms CategoryTheory.Functor.instCommShiftLiftVerdierQuotient
#print axioms CategoryTheory.Functor.commShift_liftVerdierQuotientIso_hom
#print axioms CategoryTheory.Functor.isTriangulated_liftVerdierQuotient
-- (`FourierMukai/ForStacks/Algebra/Homology/DerivedCategory/TruncationExactFunctor.lean`):
#print axioms CategoryTheory.Functor.isZero_homologyFunctor_obj_mapDerivedCategory_obj
#print axioms CategoryTheory.Functor.isIso_truncLE_map_mapDerivedCategory_map_truncLEι
#print axioms CategoryTheory.Functor.isIso_truncGE_map_mapDerivedCategory_map_truncGEπ
#print axioms CategoryTheory.Functor.mapDerivedCategoryTruncLEIso
#print axioms CategoryTheory.Functor.mapDerivedCategoryTruncGEIso
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/VerdierQuotientEquivalence.lean`):
#print axioms CategoryTheory.Functor.isLocalization_comp_trW
#print axioms CategoryTheory.Functor.isEquivalence_mapVerdierQuotient
#print axioms CategoryTheory.Functor.kernel_eq_inverseImage_kernel_of_iso
#print axioms CategoryTheory.Functor.exists_isEquivalence_liftVerdierQuotient_iso
#print axioms CategoryTheory.Functor.isEquivalence_liftVerdierQuotient
-- (`FourierMukai/Mates/EquivalenceOn.lean`):
#print axioms FourierMukai.Mates.isEquivalenceOn_of_le
#print axioms FourierMukai.Mates.isIso_map_iff_of_isEquivalenceOn
#print axioms FourierMukai.Mates.isZero_obj_iff_of_bijective_map
#print axioms FourierMukai.Mates.isZero_obj_iff_of_isEquivalenceOn
#print axioms FourierMukai.Mates.prop_iff_of_isEquivalenceOn
#print axioms FourierMukai.Mates.isIso_mate_app_of_isEquivalenceOn
#print axioms FourierMukai.Mates.isIso_unit_app_iff_of_isEquivalenceOn
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/RetractClosure.lean`):
#print axioms CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_distTriang_zero
#print axioms CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_distTriang_map
#print axioms CategoryTheory.ObjectProperty.retractClosure_iff_exists_isoClosure_biprod
#print axioms CategoryTheory.ObjectProperty.isLeast_retractClosure
#print axioms CategoryTheory.ObjectProperty.isRetractDense_iff_eq_top_of_isLeast
#print axioms CategoryTheory.ObjectProperty.prop_biprod_shift_of_prop_biprod
#print axioms CategoryTheory.ObjectProperty.IsRetractDense.prop_biprod_shift
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/FullOfQuotient.lean`):
#print axioms CategoryTheory.Functor.exists_map_eq_of_map_comp_eq
#print axioms CategoryTheory.Functor.full_of_full_of_isLocalization_trW
#print axioms CategoryTheory.Functor.full_and_faithful_of_full_of_isLocalization_trW
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/VerdierQuotientPreimage.lean`):
#print axioms CategoryTheory.Functor.isEquivalence_mapVerdierQuotient_of_isEquivalence
-- (`FourierMukai/ForStacks/CategoryTheory/Triangulated/VerdierQuotientRoofs.lean`):
#print axioms CategoryTheory.Functor.exists_map_eq_and_map_eq
#print axioms CategoryTheory.Functor.full_of_forall_exists_roof
#print axioms CategoryTheory.Functor.isInvertedBy_trW_comp_Q
#print axioms CategoryTheory.Functor.isZero_obj_of_prop_obj
