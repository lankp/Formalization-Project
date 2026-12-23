/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukaiSpaces

/-!
# Axiom audit of the algebraic-space layer

`#print axioms` for the definitions and non-vacuity theorems of `Spaces/`.  It lives in the
`FourierMukaiSpaces` library, not in `FourierMukaiTest/Audit.lean`, because importing
`FourierMukaiSpaces` there would make the default build compile AxiomMath.  Every line must print a
subset of `propext`, `Classical.choice`, `Quot.sound`.  The tagged inputs of
`results/STACKS_POLICY.md` are `Prop` definitions, not axioms; a theorem that uses
one takes it as a hypothesis.
-/

open RelativeFM.Spaces

-- Categories (GL26 §2.2)
#print axioms RelativeFM.Spaces.Dqc
#print axioms RelativeFM.Spaces.Dbqc
#print axioms RelativeFM.Spaces.DminusCoh
#print axioms RelativeFM.Spaces.DbCoh
#print axioms RelativeFM.Spaces.Perf
#print axioms RelativeFM.Spaces.supp
#print axioms RelativeFM.Spaces.DqcSupported
#print axioms RelativeFM.Spaces.cohomologySupportedOn_iff_supp_subset
-- Functors
#print axioms RelativeFM.Spaces.pull
#print axioms RelativeFM.Spaces.push
#print axioms RelativeFM.Spaces.pullPushAdj
#print axioms RelativeFM.Spaces.tensor
#print axioms RelativeFM.Spaces.isLE_tensorObj
-- Definitions 4.1 and 5.1
#print axioms RelativeFM.Spaces.IsRelativelyPerfect
#print axioms RelativeFM.Spaces.IsQuasiPerfect
-- Integral transforms (GL26 §2.3)
#print axioms RelativeFM.Spaces.transform
#print axioms RelativeFM.Spaces.transformOver
#print axioms RelativeFM.Spaces.isZero_transform_of_isZero
#print axioms RelativeFM.Spaces.isZero_transformOver_of_isZero
-- Non-vacuity
#print axioms RelativeFM.Spaces.baseSpace
#print axioms RelativeFM.Spaces.Dqc_of_isZero
#print axioms RelativeFM.Spaces.Dbqc_of_isZero
#print axioms RelativeFM.Spaces.DminusQc_of_isZero
#print axioms RelativeFM.Spaces.DminusCoh_of_isZero
#print axioms RelativeFM.Spaces.Perf_of_isZero
#print axioms RelativeFM.Spaces.IsPseudoCoherent_of_isZero
#print axioms RelativeFM.Spaces.DbCoh_of_isZero
#print axioms RelativeFM.Spaces.DqcSupported_univ_of_isZero
#print axioms RelativeFM.Spaces.isRelativelyPerfect_of_isZero
#print axioms RelativeFM.Spaces.isQuasiPerfect_of_isZero
#print axioms RelativeFM.Spaces.isCoherentOnSite_of_isZero
-- GL26 headline statements over spaces: notions
#print axioms RelativeFM.Spaces.Statements.FullyFaithfulOn
#print axioms RelativeFM.Spaces.Statements.IsEquivalenceOn
#print axioms RelativeFM.Spaces.Statements.FFOrEquivOn
#print axioms RelativeFM.Spaces.Statements.IsNoetherianSpace
#print axioms RelativeFM.Spaces.Statements.IsProperHom
#print axioms RelativeFM.Spaces.Statements.IsFlatHom
#print axioms RelativeFM.Spaces.Statements.IsFiniteTypeHom
#print axioms RelativeFM.Spaces.Statements.IsQuasiAffineHom
#print axioms RelativeFM.Spaces.Statements.Pts
#print axioms RelativeFM.Spaces.Statements.ptsTopology
#print axioms RelativeFM.Spaces.Statements.ptsMap
#print axioms RelativeFM.Spaces.Statements.Representative
#print axioms RelativeFM.Spaces.Statements.Representative.hom
#print axioms RelativeFM.Spaces.Statements.IsClosedPt
#print axioms RelativeFM.Spaces.Points.fieldObject
#print axioms RelativeFM.Spaces.Points.fieldSpace
#print axioms RelativeFM.Spaces.Points.ofHom
#print axioms RelativeFM.Spaces.Statements.cubeMap
#print axioms RelativeFM.Spaces.Statements.baseChangeKernel
#print axioms RelativeFM.Spaces.Statements.fibreTransform
#print axioms RelativeFM.Spaces.Statements.fmLocus
#print axioms RelativeFM.Spaces.Statements.FMLocus
#print axioms RelativeFM.Spaces.Statements.fmLocusOfIsProper
#print axioms RelativeFM.Spaces.Statements.FMLocusOfIsProper
-- the statements (Props; targets, not proved)
-- tagged inputs used only for non-vacuity
#print axioms RelativeFM.Spaces.Statements.Tag06LTInput
#print axioms RelativeFM.Spaces.Statements.IsQuasiCompactOfIsIsoInput
#print axioms RelativeFM.Spaces.Statements.UniversallyClosedOfIsIsoInput
#print axioms RelativeFM.Spaces.Statements.AffineQuasiSeparatedInput
-- non-vacuity
#print axioms RelativeFM.Spaces.Statements.IsEquivalenceOn.fullyFaithfulOn
#print axioms RelativeFM.Spaces.Statements.isEquivalenceOn_id
#print axioms RelativeFM.Spaces.Statements.fullyFaithfulOn_id
#print axioms RelativeFM.Spaces.Statements.fFOrEquivOn_id
#print axioms RelativeFM.Spaces.Statements.Representative.exists_represents
#print axioms RelativeFM.Spaces.Statements.isQuasiAffineHom_id
#print axioms RelativeFM.Spaces.Statements.zero_kernel_hypotheses
#print axioms RelativeFM.Spaces.Statements.FMLocus_subset_fmLocus
#print axioms RelativeFM.Spaces.Statements.isProperHom_id
#print axioms RelativeFM.Spaces.Statements.isNoetherianSpace_baseSpace
#print axioms RelativeFM.Spaces.Statements.setup_hypotheses_satisfiable
-- LP26 Corollary 1.2, affine base case (FourierMukai/AlgebraicSpace/Affine/)
#print axioms RelativeFM.Spaces.Affine.associated
#print axioms RelativeFM.Spaces.Affine.zeroLocusPoints
-- GL26 Lemma A.9 (`lem:preferred_eq_class`), compact generation of `D_{qc,Z}(X)`
-- (`FourierMukai/AlgebraicSpace/Supported/`)
-- GL26 Lemma A.9, preferred-class clause
-- (`FourierMukai/AlgebraicSpace/Supported/NeemanAbstract.lean`,
-- `StandardTStructure.lean`, `Preferred.lean`)
-- The supported Stacks 0GFI and GL26 Lemma A.9's preferred-class clause for general supports
-- (`FourierMukai/AlgebraicSpace/Supported/Koszul.lean`, `Detecting.lean`,
-- `Preferred.lean`)
-- LP26 §5 over algebraic spaces (`FourierMukai/WeakApproximability/AlgebraicSpace/`)
-- LP26 Lemma 5.9 over algebraic spaces
-- (`FourierMukai/WeakApproximability/AlgebraicSpace/PseudoCoherent.lean`)
-- Compact generators, GL26 Lemmas 2.4 and 2.5
-- (`FourierMukai/CategoricalPreliminaries/{ClassicalGenerators,Discharge}.lean`)
#print axioms RelativeFM.Spaces.Stacks.isClassicalGeneratorOnCompacts_of_isPaperGenerator
#print axioms RelativeFM.Spaces.Stacks.isLocalizingGenerator_of_isPaperGenerator
#print axioms RelativeFM.Spaces.Stacks.isPaperGenerator_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms RelativeFM.Spaces.Stacks.singlyCompactlyGenerated_iff
#print axioms
  RelativeFM.Spaces.Stacks.isEquivalence_iff_compactRestriction_isEquivalence_of_isPaperGenerator
-- LP26 Theorem 1.1 (`FourierMukai/WeakApproximability/Gluing.lean`)
#print axioms RelativeFM.Spaces.Stacks.exists_paperData_of_generator
#print axioms RelativeFM.Spaces.Stacks.eventually_hom_shift_eq_zero_of_isPaperGenerator
#print axioms RelativeFM.Spaces.Stacks.eventually_hom_shift_eq_zero_of_satisfiesPaperWA
#print axioms RelativeFM.Spaces.Stacks.exists_gluingSetup
#print axioms RelativeFM.Spaces.LP26.tStructureEquivalent_of_inPreferredClass
#print axioms RelativeFM.Spaces.LP26.inPreferredClass_of_paperData_univ
#print axioms RelativeFM.Spaces.LP26.exists_paperData_of_inPreferredClass
#print axioms RelativeFM.Spaces.LP26.tStructureEquivalent_gluedTStructure
#print axioms RelativeFM.Spaces.LP26.inPreferredClass_gluedTStructure
-- LP26 Theorem 1.1 and compactness for a coproduct universe `w` independent of the Hom
-- universe (`FourierMukai/CategoricalPreliminaries/StacksBridges.lean`,
-- `FourierMukai/WeakApproximability/Gluing.lean`)
#print axioms RelativeFM.Spaces.Stacks.isCompactObject_iff_sumUniverse_isCompactAb
#print axioms RelativeFM.Spaces.Stacks.isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq_univ
#print axioms RelativeFM.Spaces.Stacks.exists_nonneg_le_jStar_obj_of_isPaperGenerator
#print axioms RelativeFM.Spaces.Stacks.eventually_hom_biprod_shift_jShriek_eq_zero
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
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_homology_extendScalars_iff
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_iff_forall_isZero_homology
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.fgHomology_obj₃
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_of_isZero_tensor_iteratedSmulCone
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.devissage_pow
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.devissage_bounded
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.iteratedSmulCone_bounds
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_of_isZero_extendScalars_residueField
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.isZero_extendScalars_residueField_iff
#print axioms RelativeFM.Spaces.Points.DerivedNakayama.not_isZero_extendScalars_single_self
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
-- GL26 Corollary 6.18, Theorem 1.5 (`Dbcoh/Corollary618.lean`, `Dbcoh/Theorem15.lean`)
-- GL26 Proposition 12.8 (`FourierMukai/Openness/Locus/`), with its helpers in §5 and §6
-- GL26 §12 (`FourierMukai/Openness/`): transport along isomorphisms, iterated base change, Lemma
-- 12.2,
-- Corollaries 12.4, 12.5
-- Remark 2.7, the case of D_qc
-- Theorem 12.9, Theorem 1.2
-- Theorem 12.3: the loci as complements of images of supports
-- Corollary 12.5 (1), Fourier–Mukai partners
-- GL26 Appendix A (Lemmas A.1, A.2, A.3, A.7, A.8)
#print axioms RelativeFM.Spaces.AppendixA.coprod_shiftTail_of_retract
#print axioms RelativeFM.Spaces.AppendixA.glued_tStructure_of_recollement_core
#print axioms RelativeFM.Spaces.AppendixA.glued_tStructure_of_recollement
-- GL26 Lemma A.8, the categorical steps
-- (`FourierMukai/PreferredEquivalence/GluingStandard.lean`):
#print axioms RelativeFM.Spaces.AppendixA.le_jStar_of_le
#print axioms RelativeFM.Spaces.AppendixA.le_gluedLe_of_le
#print axioms RelativeFM.Spaces.AppendixA.gluedLe_le_le
#print axioms RelativeFM.Spaces.AppendixA.tStructureEquivalent_of_gluedLe
#print axioms RelativeFM.Spaces.AppendixA.isCompactAb_shift
#print axioms RelativeFM.Spaces.AppendixA.shiftTail_eq_of_iso
#print axioms RelativeFM.Spaces.AppendixA.iStarBiprodShiftIso
#print axioms RelativeFM.Spaces.AppendixA.inPreferredClass_of_recollement
-- compactly generated `t`-structures for the coproduct universe of `D_qc`
-- (`FourierMukai/PreferredEquivalence/CompactTStructure.lean`):
#print axioms RelativeFM.Spaces.AppendixA.exists_tStructure_le_zero_eq_coprod
#print axioms RelativeFM.Spaces.AppendixA.ge_one_iff_of_le_zero_eq_coprod
-- GL26 Proposition 5.6, Lemmas 5.13, 5.14 (`FourierMukai/RelativelyQuasiPerfect/`)
-- GL26 Lemma 2.13 and Lemmas 7.19, 7.20, 7.21 over algebraic spaces (`FourierMukai/Mates/`)
-- GL26 Lemma 7.20 (1) ⟹ (3), pieces (`FourierMukai/Mates/`)
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_vert_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_left_app_of_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_app_congr
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_left_app_of_two_decompositions
#print axioms RelativeFM.BaseChangeMates.PullPushData.rho_horiz_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_horiz_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_horiz_comp_app
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_horiz_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_of_isIso_app_pull_of_retract
-- GL26 Lemma 5.10 and Stacks 08J9
-- (`FourierMukai/RelativelyQuasiPerfect/DualRelativelyPerfect.lean`)
-- GL26 Proposition 5.12, part (II)
-- GL26 Proposition 5.16, the monoidal part
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bijective_twistEvaluation
#print axioms RelativeFM.Spaces.QuasiPerfectRest.whiskerLeft_tensorLeftHomEquiv_twistEvaluation
#print axioms RelativeFM.Spaces.QuasiPerfectRest.bijective_pushEvaluation
#print axioms RelativeFM.Spaces.QuasiPerfectRest.whiskerRight_biduality_comp
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_biduality_of_isIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushPairing_braiding
#print axioms RelativeFM.Spaces.QuasiPerfectRest.map_biduality_comp
-- GL26 Lemma 10.2 on `D_qc` over algebraic spaces (`FourierMukai/Mates/MateRestrict.lean`,
-- `FourierMukai/BaseChange/MorphismOfAdjoints.lean`)
-- GL26 Lemma 2.13, `Δ`: `d_{f,g}`, `c_{f,g}` commute with the shifts
-- (`FourierMukai/Mates/ShiftLemmas.lean`, `FourierMukai/Mates/Delta.lean`)
-- GL26 Lemma 2.13, `Δ`, on `D_qc` (`FourierMukai/Mates/ShiftRestrict.lean`,
-- `FourierMukai/Mates/DeltaQc.lean`)
-- GL26 Lemma 2.13, monoidal: `D(𝒪_X)`, `D_qc(X)` symmetric monoidal, `Lf^*` monoidal
-- (`FourierMukai/Mates/Monoidal.lean`, `MonoidalRestrict.lean`, `MonoidalPull.lean`)
#print axioms RelativeFM.Functor.CommShift₂.ofPostcompInt
-- Lank 2026c, Proposition 1.4 (GL26 Lemma 7.20 (1) ⟹ (3)): `Ls^*` essentially dense for `s`
-- separated étale (`FourierMukai/Mates/SplitUnit.lean`, `ClopenSplit.lean`,
-- `EssentiallyDense.lean`)

-- GL26 §8, derived reflexivity
-- Perfect objects are dualizable (Stacks 0FPV); `Lf^*` symmetric monoidal (GL26 Lemma 2.13);
-- GL26 Proposition 5.12 for perfect `B`
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionMapRight
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionMapRight_naturality_left
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionFormulaMap_eq
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_projectionFormulaMap
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparison
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparison_naturality
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonNatTrans
#print axioms RelativeFM.Spaces.QuasiPerfectRest.projectionMapRight_cap
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorIso
#print axioms RelativeFM.Spaces.QuasiPerfectRest.pushTensorIso_inv_cap
#print axioms RelativeFM.Spaces.QuasiPerfectRest.homEquiv_symm_comp_tensorRightIsoInternalHom
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonHomEquiv
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonHomEquiv_eq
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonHomEquiv_naturality
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparisonHomEquiv_apply
#print axioms RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparison
#print axioms RelativeFM.Spaces.QuasiPerfectRest.homEquiv_symm_tensorComparison
-- GL26 Lemma 9.1 (`FourierMukai/BaseChange/Adjoints/`)
-- GL26 Lemma 9.2, the morphism `θ_E` (`FourierMukai/BaseChange/Adjoints/RelativeDual.lean`)
-- GL26 Proposition 9.3, Lemma 9.5, Proposition 9.6, factorized
-- (`BaseChangeAdjoints/Transform.lean`)
-- GL26 Corollary 9.4 (statement, `BaseChangeAdjoints/Corollary94.lean`)

-- GL26 Lemma 10.9 (`DescentAscent/Generation.lean`, `DescentAscent/Lemma109.lean`)
-- GL26 Propositions 10.5 and 10.12 (`DescentAscent/Ascent.lean`,
-- `DescentAscent/Proposition1012.lean`)

-- Closed points and field-valued points (`FourierMukai/AlgebraicSpace/Points/ClosedPoints.lean`)
#print axioms RelativeFM.Spaces.Points.exists_isClosedPt_of_isClosed
#print axioms RelativeFM.Spaces.Points.isQuasiAffineHom_of_isAffineHom
#print axioms RelativeFM.Spaces.Points.Representative.isQuasiAffineHom_hom
#print axioms RelativeFM.Spaces.Points.exists_common_representative

-- Stacks 07UB for `D^+_coh`, `D^b_coh` (piece P1 of GL26 Lemma 5.15;
-- `FourierMukai/AlgebraicSpace/Coherence/`)

-- GL26 §9: Lemma 9.2 statement, Propositions 9.3, 9.6 from it
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_of_whiskerRight_comp_eq
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.map_rightAdjointLaxMonoidal_μ_comp_counit
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.map_rightAdjointLaxMonoidal_ε_comp_counit
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_mateEquiv
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_conjugateEquiv
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.app_unit_comp_η_of_δ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isMonoidal_of_δ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.pushPairing_eq_μ
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.bijective_whiskerRight_comp_iso
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.bijective_whiskerRight_whiskerLeft_comp
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_map_of_evaluation
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.map_contraction_comp
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.twistEvaluation_map
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_map_whiskerRight_of_isIso_map
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.mateEquiv_inv_trace
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.isIso_map_of_mates
#print axioms RelativeFM.Spaces.BaseChangeAdjoints.bijective_map_evaluation
#print axioms RelativeFM.Spaces.Elliptic.IsEllipticFibration
#print axioms RelativeFM.Spaces.Elliptic.nonempty_shift_obj₃_iso_single_kernel
#print axioms RelativeFM.Spaces.Elliptic.geometricallyConnected_of_geometricallyIrreducible
#print axioms RelativeFM.Spaces.Elliptic.IsGenusOneCurve.isIso_globalSections
#print axioms RelativeFM.Spaces.Elliptic.IsGenusOneCurve.isIntegral
#print axioms RelativeFM.Spaces.Elliptic.isProper_of_isPullback
#print axioms RelativeFM.Spaces.Elliptic.IsGenusOneCurve.of_isPullback
#print axioms RelativeFM.Spaces.Elliptic.isGorensteinLocalRing_stalk_baseChange
#print axioms RelativeFM.Spaces.Elliptic.isProper_yoneda_map_iff
#print axioms RelativeFM.Spaces.Elliptic.isProper_of_fibre
#print axioms RelativeFM.Spaces.Elliptic.IsEllipticFibration.exists_fibre
#print axioms RelativeFM.Spaces.Elliptic.isGorenstein_of_fibre
#print axioms RelativeFM.Spaces.Elliptic.Representative.extend_point
#print axioms RelativeFM.Spaces.Elliptic.Representative.extend_represents
#print axioms RelativeFM.Spaces.Elliptic.Representative.algClosure_point
-- GL26 Remark 2.6 (`FourierMukai/Invariance/`), and its statement

-- GL26 Definition C.3 (`FourierMukai/IntegralTransform/Kernels/Induced.lean`)
#print axioms RelativeFM.Spaces.Elliptic.baseChange_comp_diagEval
#print axioms RelativeFM.Spaces.Elliptic.exists_counit_lift
#print axioms RelativeFM.Spaces.Elliptic.adjunctionEvaluationData
#print axioms RelativeFM.Spaces.Elliptic.existsUnique_desc_of_isColimit
#print axioms RelativeFM.Spaces.Elliptic.finite_of_adjunction
#print axioms RelativeFM.Spaces.Elliptic.bounded_of_adjunction
#print axioms RelativeFM.Spaces.Elliptic.res_distinguished
#print axioms RelativeFM.Spaces.Elliptic.isEquivalence_resFunctor_of_twist

-- GL26 Proposition 5.12, naturality in `G`
#print axioms RelativeFM.Spaces.QuasiPerfectRest.internalHomStrength_naturality_right
#print axioms RelativeFM.Spaces.QuasiPerfectRest.comparison_naturality_right
#print axioms RelativeFM.Spaces.QuasiPerfectRest.tensorComparison_naturality_left
-- AxiomMath, the canonical map of Stacks 06YU commutes with the shifts in each variable
#print axioms CochainComplex.KFlatBifunctor.toTensorSecond_commShift
#print axioms CochainComplex.KFlatBifunctor.toTensorFirst_commShift
#print axioms RelativeFM.Spaces.Supported.genCoaisle
#print axioms RelativeFM.Spaces.Supported.DetectsBelowUniformly
#print axioms RelativeFM.Spaces.Supported.eq_zero_of_shift
#print axioms RelativeFM.Spaces.Supported.isGE_of_retract
#print axioms RelativeFM.Spaces.Supported.tStructureEquivalent_of_detectsBelowUniformly
#print axioms RelativeFM.Spaces.Supported.bndFrom
#print axioms RelativeFM.Spaces.Supported.triangEnvelope_le_bndFrom
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_of_mem_triangEnvelope
#print axioms RelativeFM.Spaces.Supported.detectsBelowUniformly_of_detectsBelow
#print axioms RelativeFM.Spaces.Supported.compactTStructure_hypotheses
#print axioms RelativeFM.Spaces.BaseChange.canonical_iso_comp_id
#print axioms RelativeFM.Spaces.BaseChange.pullPushData
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.beta_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.inv_theta_horiz_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.beta_horiz_comp
#print axioms RelativeFM.BaseChangeMates.beta_vert_comp_const
#print axioms RelativeFM.Spaces.Mates.resAdj
#print axioms RelativeFM.Spaces.Mates.isIso_resTwoCell_iff
#print axioms RelativeFM.Spaces.Mates.mateEquiv_resTwoCell
#print axioms RelativeFM.Spaces.Mates.mateEquiv_resTwoCell_top
#print axioms RelativeFM.Spaces.Mates.commShift_of_whiskerLeft_essSurj
#print axioms RelativeFM.Spaces.Mates.commShift_of_isLeftDerivedFunctor
#print axioms RelativeFM.Spaces.Mates.commShift_compCounit_aux
#print axioms RelativeFM.Spaces.Mates.commShift_conjugateEquiv
#print axioms RelativeFM.Spaces.Mates.commShift_mapHomotopyCategory
#print axioms RelativeFM.Spaces.Mates.commShift_mapHomotopyCategoryId
#print axioms RelativeFM.Spaces.Mates.commShift_mapHomotopyCategoryCompIso
#print axioms RelativeFM.Spaces.Mates.commShift_res_to_comp
#print axioms RelativeFM.Spaces.Mates.commShift_res_to_id
#print axioms RelativeFM.Spaces.Mates.commShift_res_unit
#print axioms RelativeFM.Spaces.Mates.liftMonoidal
#print axioms RelativeFM.Spaces.Mates.liftMonoidal_μ_hom
#print axioms RelativeFM.Spaces.Mates.liftBraided
-- AxiomMath, the derived tensor data: the compatibility with shifts and its transports
#print axioms CategoryTheory.Localization.commShift₂Int_of_lifting₂
#print axioms Stacks.SheafOfModules.toTensorCurried_commShift₂Int
#print axioms CochainComplex.DerivedTensor.comparison_commShift_left_of_iso
#print axioms CochainComplex.DerivedTensor.comparison_commShift_right_of_iso
#print axioms RelativeFM.Spaces.Points.exists_isClosedPt_mem_closure
-- Weak approximability of `D_{V(I)}(A)` (`FourierMukai/WeakApproximability/Affine/`)
#print axioms RelativeFM.isClosedUnderColimitsOfShape_coreflective
#print axioms RelativeWeakApprox.Affine.preservesColimitsOfShape_ι_derivedPowerTorsionProperty
-- The derived category of a ring (`FourierMukai/WeakApproximability/Affine/`)
#print axioms RelativeWeakApprox.Affine.isPaperGenerator_singleFunctor_regularModule
#print axioms RelativeWeakApprox.Affine.singleFunctor_regularModule_mem_le_zero
#print axioms RelativeWeakApprox.Affine.singleFunctor_regularModule_hom_eq_zero
#print axioms RelativeWeakApprox.Affine.eventuallyHomZero_singleFunctor_regularModule
#print axioms RelativeWeakApprox.Affine.hasCoproducts_derivedCategory
#print axioms RelativeWeakApprox.Affine.isCompactAb_singleFunctor_regularModule
#print axioms RelativeWeakApprox.Affine.isCompactAb_iff_isPerfect
#print axioms RelativeWeakApprox.Affine.le_zero_eq_coprod_shiftTail_regularModule
#print axioms RelativeWeakApprox.Affine.exists_approximation_triangle
#print axioms RelativeWeakApprox.Affine.singlyCompactlyGenerated_singleFunctor_regularModule
#print axioms RelativeWeakApprox.Affine.compactHomZeroAtTop
#print axioms RelativeWeakApprox.Affine.paperWeakApproximationData
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_derivedCategory
#print axioms RelativeWeakApprox.Affine.inPreferredClass_tStructure
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_idealSupported
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_of_fg
-- `D_QCoh(𝒪_X)` at the spelling `X.Modules` (`FourierMukai/ForStacks/AlgebraicGeometry/`)
#print axioms Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isTriangulated_derivedCategoryB_modules
#print axioms Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isClosedUnderIsomorphisms_derivedCategoryB_modules
-- `D_{V(I)}(A)` (`FourierMukai/ForStacks/`), its standard `t`-structure and its coreflectivity
#print axioms Dualizing.isStableUnderRetracts_derivedPowerTorsionProperty
#print axioms RelativeWeakApprox.Affine.hasInducedTStructure_derivedPowerTorsionProperty
#print axioms RelativeWeakApprox.Affine.coreflective_ι_derivedPowerTorsionProperty
-- Transport of span transforms (`FourierMukai/IntegralTransform/Transport.lean`)
#print axioms RelativeFM.Spaces.pullEquivOfIsIso
#print axioms RelativeFM.Spaces.instIsIsoUnitPullPushAdj
#print axioms RelativeFM.Spaces.pullPushIsoOfIsIso
#print axioms RelativeFM.Spaces.pullTensorRightIso
#print axioms RelativeFM.Spaces.spanTransformPullIso
#print axioms RelativeFM.Spaces.spanTransformIsoTransformOverSymm
-- Smooth morphisms of algebraic spaces tested on points, [GL26b] §5
-- (`FourierMukai/AlgebraicSpace/Smooth.lean`)
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd
#print axioms RelativeFM.Spaces.Smooth.isRegularSpace_of_isSmoothHom
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd_comp_iff
#print axioms RelativeFM.Spaces.Smooth.exists_etale_chart_pullback
#print axioms RelativeFM.Spaces.Smooth.exists_chart_pullback_hom
#print axioms RelativeFM.Spaces.Smooth.smooth_fiberToSpecResidueField_of_forall_representative
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_of_forall_representative
#print axioms RelativeFM.Spaces.Smooth.smooth_of_smooth_of_common_representative
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd_of_forall_exists_represents
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_tfae
#print axioms RelativeFM.Spaces.Smooth.isRegular_pullback_of_isRegularSpace_pullback
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_of_forall_isRegularSpace_pullback
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_iff_forall_isRegularSpace_pullback
#print axioms RelativeFM.Spaces.Smooth.isSmoothHom_id
#print axioms RelativeFM.Spaces.Smooth.isFlatHom_id
#print axioms RelativeFM.Spaces.Smooth.isLocallyOfFinitePresentationHom_id
#print axioms RelativeFM.Spaces.Smooth.isRegularSpace_fieldSpace
-- The regular locus of algebraic spaces and the site's local rings, [GL26b] §5
-- (`FourierMukai/AlgebraicSpace/Regular.lean`, `FourierMukai/ForStacks/AlgebraicGeometry/Size/`)
#print axioms AlgebraicGeometry.BigFppfSite.contains_spec_of_cardinalMk_le
#print axioms AlgebraicGeometry.BigFppfSite.contains_spec_residueField
#print axioms RelativeFM.Spaces.Regular.isDecentSpace_of_isNoetherianSpace
#print axioms IsLocalization.AtPrime.isRegularLocalRing
#print axioms AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_of_specializes
#print axioms RelativeFM.Spaces.Regular.isRegularAt_of_specializes
#print axioms RelativeFM.Spaces.Regular.isRegularSpace_iff_forall_isRegularAt
#print axioms RelativeFM.Spaces.Regular.isRegularSpace_iff_forall_isClosedPt
#print axioms RelativeFM.Spaces.Regular.isNoetherianSpace_yonedaSpace_of_isRegularRing
#print axioms RelativeFM.Spaces.Regular.isRegularAt_yonedaSpace_of_isRegularRing
-- Thick envelopes along triangulated functors (`FourierMukai/ForStacks/CategoryTheory/`)
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_map_le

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
#print axioms FourierMukai.CompleteIntersection.exact_torOne_kerTensorToRing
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
#print axioms FourierMukai.CompleteIntersection.exists_section_conormalTruncationTriangle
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
-- `FourierMukai/WeakApproximability/Affine/ModuleDerivedCategory.lean`
#print axioms RelativeWeakApprox.Affine.exists_isLE_and_hom_eq_zero_of_isPerfect
#print axioms RelativeWeakApprox.Affine.isCompactAb_of_isPerfect
-- `FourierMukai/WeakApproximability/Affine/SupportedApproximation.lean`
#print axioms RelativeWeakApprox.Affine.isCompactAb_supportedKoszul
#print axioms RelativeWeakApprox.Affine.isPaperGenerator_supportedKoszul
#print axioms RelativeWeakApprox.Affine.exists_supportedKoszul_mem_le_and_hom_eq_zero
#print axioms RelativeWeakApprox.Affine.exists_derivedKoszul_pow_factorization
#print axioms RelativeWeakApprox.Affine.exists_factorization_sigmaDesc
#print axioms RelativeWeakApprox.Affine.exists_h0_epi_supportedKoszul
#print axioms RelativeWeakApprox.Affine.exists_paperWeakApproximationData_supportedKoszul
-- `FourierMukai/WeakApproximability/Affine/SupportedTStructure.lean`
#print axioms RelativeWeakApprox.Affine.exists_supported_triangle_of_h0_epi
#print axioms RelativeWeakApprox.Affine.powerTorsionStandardTStructure
-- `FourierMukai/WeakApproximability/CoprodOfComplexes.lean`
#print axioms RelativeWeakApprox.coprod_Q_stupidTrunc
#print axioms RelativeWeakApprox.coprod_Q_coproductComplex
#print axioms RelativeWeakApprox.coprod_Q_pt_of_telescope
#print axioms RelativeWeakApprox.coprod_Q_obj_projective_of_isStrictlyLE_zero
-- `FourierMukai/WeakApproximability/CoreflectiveSubcategory.lean`
#print axioms RelativeWeakApprox.coprod_le_of_coreflective
#print axioms RelativeWeakApprox.coprod_inverseImage_ι
#print axioms RelativeWeakApprox.inverseImage_ι_shiftInterval
#print axioms RelativeWeakApprox.homZeroLeft_shift_obj
-- `FourierMukai/WeakApproximability/Affine/SupportedWeakApproximability.lean`
#print axioms RelativeWeakApprox.Affine.exists_paperWeakApproximationData_of_fg
#print axioms RelativeWeakApprox.Affine.satisfiesPaperWA_principalSupported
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
