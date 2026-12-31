/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometrySpaces

/-!
# Axiom audit of the algebraic-space layer

`#print axioms` for the definitions and non-vacuity theorems on algebraic spaces.  It lives in the
`DerivedCategoriesAndAlgebraicGeometrySpaces` library, not in `test/Audit.lean`, because importing
`DerivedCategoriesAndAlgebraicGeometrySpaces` there would make the default build compile AxiomMath.
Every line must print a
subset of `propext`, `Classical.choice`, `Quot.sound`.
-/


-- Categories (GL26 §2.2)
#print axioms DCAG.AlgebraicSpace.Dqc
#print axioms DCAG.AlgebraicSpace.Dbqc
#print axioms DCAG.AlgebraicSpace.DminusCoh
#print axioms DCAG.AlgebraicSpace.DbCoh
#print axioms DCAG.AlgebraicSpace.Perf
#print axioms DCAG.AlgebraicSpace.supp
#print axioms DCAG.AlgebraicSpace.DqcSupported
#print axioms DCAG.AlgebraicSpace.cohomologySupportedOn_iff_supp_subset
-- Functors
#print axioms DCAG.AlgebraicSpace.pull
#print axioms DCAG.AlgebraicSpace.push
#print axioms DCAG.AlgebraicSpace.pullPushAdj
#print axioms DCAG.AlgebraicSpace.tensor
#print axioms DCAG.AlgebraicSpace.isLE_tensorObj
-- Definitions 4.1 and 5.1
#print axioms DCAG.RelativelyPerfect.IsRelativelyPerfect
#print axioms DCAG.RelativelyPerfect.IsQuasiPerfect
-- Integral transforms (GL26 §2.3)
#print axioms DCAG.IntegralTransform.transform
#print axioms DCAG.IntegralTransform.transformOver
#print axioms DCAG.IntegralTransform.isZero_transform_of_isZero
#print axioms DCAG.IntegralTransform.isZero_transformOver_of_isZero
-- Non-vacuity
#print axioms DCAG.AlgebraicSpace.baseSpace
#print axioms DCAG.AlgebraicSpace.dqc_of_isZero
#print axioms DCAG.AlgebraicSpace.dbqc_of_isZero
#print axioms DCAG.AlgebraicSpace.dminusQc_of_isZero
#print axioms DCAG.AlgebraicSpace.dminusCoh_of_isZero
#print axioms DCAG.AlgebraicSpace.perf_of_isZero
#print axioms DCAG.AlgebraicSpace.isPseudoCoherent_of_isZero
#print axioms DCAG.AlgebraicSpace.dbCoh_of_isZero
#print axioms DCAG.AlgebraicSpace.dqcSupported_univ_of_isZero
#print axioms DCAG.AlgebraicSpace.isRelativelyPerfect_of_isZero
#print axioms DCAG.AlgebraicSpace.isQuasiPerfect_of_isZero
#print axioms DCAG.AlgebraicSpace.isCoherentOnSite_of_isZero
-- GL26 headline statements over spaces: notions
#print axioms DCAG.CategoricalPreliminaries.FullyFaithfulOn
#print axioms DCAG.CategoricalPreliminaries.IsEquivalenceOn
#print axioms DCAG.CategoricalPreliminaries.FFOrEquivOn
#print axioms DCAG.AlgebraicSpace.IsNoetherianSpace
#print axioms DCAG.AlgebraicSpace.IsProperHom
#print axioms DCAG.AlgebraicSpace.IsFlatHom
#print axioms DCAG.AlgebraicSpace.IsFiniteTypeHom
#print axioms DCAG.AlgebraicSpace.IsQuasiAffineHom
#print axioms DCAG.AlgebraicSpace.Pts
#print axioms DCAG.AlgebraicSpace.instTopologicalSpacePts
#print axioms DCAG.AlgebraicSpace.ptsMap
#print axioms DCAG.AlgebraicSpace.Representative
#print axioms DCAG.AlgebraicSpace.Representative.hom
#print axioms DCAG.AlgebraicSpace.IsClosedPt
#print axioms DCAG.AlgebraicSpace.fieldObject
#print axioms DCAG.AlgebraicSpace.fieldSpace
#print axioms DCAG.AlgebraicSpace.ofHom
#print axioms DCAG.IntegralTransform.cubeMap
#print axioms DCAG.IntegralTransform.baseChangeKernel
#print axioms DCAG.IntegralTransform.fibreTransform
#print axioms DCAG.Openness.fmLocus
#print axioms DCAG.Openness.FMLocus
#print axioms DCAG.Openness.fmLocusOfIsProper
#print axioms DCAG.Openness.FMLocusOfIsProper
-- restriction of functors to full subcategories
#print axioms DCAG.CategoricalPreliminaries.IsEquivalenceOn.fullyFaithfulOn
-- LP26 Corollary 1.2, affine base case
-- (library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Affine/)
#print axioms DCAG.AlgebraicSpace.Affine.associated
#print axioms DCAG.AlgebraicSpace.Affine.zeroLocusPoints
-- GL26 Lemma A.9 (`lem:preferred_eq_class`), compact generation of `D_{qc,Z}(X)`
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Supported/`)
-- GL26 Lemma A.9, preferred-class clause
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Supported/DetectsBelow.lean`)
-- LP26 §5 over algebraic spaces
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/`)
-- LP26 Lemma 5.9 over algebraic spaces
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/PseudoCoherent.lean`)
-- Compact generators, GL26 Lemmas 2.4 and 2.5
-- (`library/TriangulatedCategories/Generation/ClassicalGenerators.lean`)
#print axioms
    DCAG.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_of_isZeroDetecting
#print axioms DCAG.CategoricalPreliminaries.isLocalizingGenerator_of_isZeroDetecting
#print axioms
    DCAG.CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb
#print axioms DCAG.CategoricalPreliminaries.singlyCompactlyGenerated_iff
-- LP26 Theorem 1.1 (`library/TriangulatedCategories/WeakApproximability/Gluing.lean`)
#print axioms DCAG.WeakApproximability.exists_weakApproximationData_of_generator
#print axioms DCAG.WeakApproximability.eventually_hom_shift_eq_zero_of_isZeroDetecting
#print axioms DCAG.WeakApproximability.eventually_hom_shift_eq_zero_of_isWeaklyApproximable
#print axioms DCAG.WeakApproximability.exists_gluingSetup
#print axioms DCAG.WeakApproximability.exists_gluingSetup_of_le
#print axioms DCAG.WeakApproximability.tStructureEquivalent_of_inPreferredClass
#print axioms DCAG.WeakApproximability.inPreferredClass_of_weakApproximationData_univ
#print axioms DCAG.WeakApproximability.exists_weakApproximationData_of_inPreferredClass
#print axioms DCAG.WeakApproximability.tStructureEquivalent_gluedTStructure
#print axioms DCAG.WeakApproximability.inPreferredClass_gluedTStructure
-- LP26 Theorem 1.1 and compactness for a coproduct universe `w` independent of the Hom
-- universe (`library/TriangulatedCategories/StacksBridges.lean`,
-- `library/TriangulatedCategories/WeakApproximability/Gluing.lean`)
#print axioms DCAG.CategoricalPreliminaries.isCompactObject_iff_isCompactAb
#print axioms
    DCAG.CategoricalPreliminaries.isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq
#print axioms DCAG.WeakApproximability.exists_nonneg_le_jStar_obj_of_isZeroDetecting
#print axioms DCAG.WeakApproximability.eventually_hom_biprod_shift_jShriek_eq_zero
-- GL26 Lemmas A.4 and A.6 over algebraic spaces
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/Recollement.lean`)
-- LP26 Definition 5.3 and Proposition 5.8 (W.A.) over algebraic spaces
-- LP26 Corollary 1.2 over algebraic spaces
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/Approximable.lean`)

-- LP26 Corollary 1.2, coherence for Noetherian `X`
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/Coherence.lean`)

-- GL26 Lemmas 2.14, 2.15, 2.18, 3.2
-- (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Conservative/`)
-- GL26 Lemmas 2.8, 2.9 (independence of the representative), 2.19
#print axioms DCAG.AlgebraicSpace.DerivedNakayama.isZero_homology_extendScalars_iff
#print axioms DCAG.AlgebraicSpace.DerivedNakayama.fgHomology_obj₃
#print axioms DCAG.AlgebraicSpace.DerivedNakayama.isZero_of_isZero_tensor_iteratedSmulCone
#print axioms DCAG.AlgebraicSpace.DerivedNakayama.devissage_pow
#print axioms DCAG.AlgebraicSpace.DerivedNakayama.iteratedSmulCone_bounds
#print axioms
    DCAG.AlgebraicSpace.DerivedNakayama.isZero_of_isZero_extendScalars_residueField
#print axioms DCAG.AlgebraicSpace.DerivedNakayama.isZero_extendScalars_residueField_iff
-- GL26 §2.4, duality for spaces (`library/TopicsForDerivedCategoriesInGeometry/Duality/`)
-- GL26 §2.2 internal Hom: Lemmas 2.10, 2.11, 2.16 (with the
-- naturality of 2.10 in `K` and `M`)
-- GL26 §5 quasi-perfect objects: Lemmas 5.3 (1), (2), 5.9
-- (`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/`)
-- GL26 §2.3 functoriality on kernels: Lemmas 2.25, 2.26
-- (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/Kernels/`)
-- GL26 Lemma 5.4 (`lem:neeman2023cor5_10`), box products of compact generators
-- (`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/BoxGeneration/`)
-- GL26 §3 (`sec:perfectness`): Lemmas 3.1 (`lem:23`), 3.3 (`lem:34`), Proposition 3.12
-- (`prop:perfectness`), the implications proved
-- GL26 Lemmas 3.5, 3.7, 3.8 (`library/TopicsForDerivedCategoriesInGeometry/Perfectness/Locality/`)
-- GL26 §6, second half: Lemmas 6.10, 6.12, 6.13, Proposition 6.8
-- GL26 Corollary 6.18, Theorem 1.5
-- (`BaseChange/BoundedCoherent/{NoetherianBaseChange,BaseChangeCoherent}.lean`)
-- GL26 Proposition 12.8
-- (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Locus/`), with its
-- helpers in §5 and §6
-- GL26 §12 (`FourierMukai/Openness/`): transport along isomorphisms, iterated base change, Lemma
-- 12.2,
-- Corollaries 12.4, 12.5
-- Remark 2.7, the case of D_qc
-- Theorem 12.9, Theorem 1.2
-- Theorem 12.3: the loci as complements of images of supports
-- Corollary 12.5 (1), Fourier–Mukai partners
-- GL26 Appendix A (Lemmas A.1, A.2, A.3, A.7, A.8)
#print axioms DCAG.PreferredEquivalence.coprod_shiftTail_eq_gluedLe_of_recollement
#print axioms DCAG.PreferredEquivalence.glued_tStructure_of_recollement
-- GL26 Lemma A.8, the categorical steps
-- (`library/TriangulatedCategories/PreferredEquivalence/GluingStandard.lean`):
#print axioms DCAG.PreferredEquivalence.le_jStar_of_le
#print axioms DCAG.PreferredEquivalence.le_gluedLe_of_le
#print axioms DCAG.PreferredEquivalence.gluedLe_le_le
#print axioms DCAG.PreferredEquivalence.tStructureEquivalent_of_gluedLe
#print axioms DCAG.PreferredEquivalence.shiftTail_eq_of_iso
#print axioms DCAG.PreferredEquivalence.iStarBiprodShiftIso
#print axioms DCAG.PreferredEquivalence.inPreferredClass_of_recollement
-- compactly generated `t`-structures for the coproduct universe of `D_qc`
-- (`library/TriangulatedCategories/PreferredEquivalence/CompactTStructure.lean`):
#print axioms DCAG.PreferredEquivalence.exists_tStructure_le_zero_eq_coprod
-- GL26 Proposition 5.6, Lemmas 5.13, 5.14
-- (`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/`)
-- GL26 Lemma 2.13 and Lemmas 7.19, 7.20, 7.21 over algebraic spaces
-- GL26 Lemma 7.20 (1) ⟹ (3), pieces
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_vert_comp_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_vert_comp_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_left_app_of_vert_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_app_congr
#print axioms
    DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_left_app_of_two_decompositions
#print axioms DCAG.CategoricalPreliminaries.PullPushData.rho_horiz_comp_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_horiz_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.theta_horiz_comp_app
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_horiz_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_of_isIso_app_pull_of_retract
-- GL26 Lemma 5.10 and Stacks 08J9
-- (`RelativelyQuasiPerfect/DualRelativelyPerfect.lean`)
-- GL26 Proposition 5.12, part (II)
-- GL26 Proposition 5.16, the monoidal part
#print axioms DCAG.RelativelyQuasiPerfect.bijective_twistEvaluation
#print axioms DCAG.RelativelyQuasiPerfect.whiskerLeft_tensorLeftHomEquiv_twistEvaluation
#print axioms DCAG.RelativelyQuasiPerfect.bijective_pushEvaluation
#print axioms DCAG.RelativelyQuasiPerfect.whiskerRight_biduality_comp
#print axioms DCAG.RelativelyQuasiPerfect.isIso_biduality_of_isIso
#print axioms DCAG.RelativelyQuasiPerfect.pushPairing_braiding
#print axioms DCAG.RelativelyQuasiPerfect.map_biduality_comp
-- GL26 Lemma 10.2 on `D_qc` over algebraic spaces
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/MateRestrict.lean`,
-- `FourierMukaiTheory/BaseChange/MorphismOfAdjoints.lean`)
-- GL26 Lemma 2.13, `Δ`: `d_{f,g}`, `c_{f,g}` commute with the shifts
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/ShiftLemmas.lean`,
-- `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Delta.lean`)
-- GL26 Lemma 2.13, `Δ`, on `D_qc`
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/ShiftRestrict.lean`,
-- `AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/DeltaQc.lean`)
-- GL26 Lemma 2.13, monoidal: `D(𝒪_X)`, `D_qc(X)` symmetric monoidal, `Lf^*` monoidal
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal.lean`, `MonoidalRestrict.lean`,
-- `MonoidalPull.lean`)
#print axioms DCAG.Mates.Functor.CommShift₂.ofPostcompInt
-- Lank 2026c, Proposition 1.4 (GL26 Lemma 7.20 (1) ⟹ (3)): `Ls^*` essentially dense for `s`
-- separated étale
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/SplitUnit.lean`, `ClopenSplit.lean`,
-- `EssentiallyDense.lean`)

-- GL26 §8, derived reflexivity
-- Perfect objects are dualizable (Stacks 0FPU); `Lf^*` symmetric monoidal (GL26 Lemma 2.13);
-- GL26 Proposition 5.12 for perfect `B`
#print axioms DCAG.RelativelyQuasiPerfect.projectionMapRight
#print axioms DCAG.RelativelyQuasiPerfect.projectionMapRight_naturality_left
#print axioms DCAG.RelativelyQuasiPerfect.projectionFormulaMap_eq
#print axioms DCAG.RelativelyQuasiPerfect.isIso_projectionFormulaMap
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparison
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparison_naturality
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparisonNatTrans
#print axioms DCAG.RelativelyQuasiPerfect.projectionMapRight_cap
#print axioms DCAG.RelativelyQuasiPerfect.pushTensorIso
#print axioms DCAG.RelativelyQuasiPerfect.pushTensorIso_inv_cap
#print axioms DCAG.RelativelyQuasiPerfect.homEquiv_symm_comp_tensorRightIsoInternalHom
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparisonHomEquiv
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparisonHomEquiv_eq
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparisonHomEquiv_naturality
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparisonHomEquiv_apply
#print axioms DCAG.RelativelyQuasiPerfect.isIso_tensorComparison
#print axioms DCAG.RelativelyQuasiPerfect.homEquiv_symm_tensorComparison
-- GL26 Lemma 9.1 (`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/`)
-- GL26 Lemma 9.2, the morphism `θ_E`
-- (`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/RelativeDual.lean`)
-- GL26 Proposition 9.3, Lemma 9.5, Proposition 9.6, factorized
-- (`FourierMukaiTheory/BaseChange/Adjoints/Transform.lean`)
-- GL26 Corollary 9.4
-- (`FourierMukaiTheory/BaseChange/Adjoints/AdjointKernel.lean`)

-- GL26 Lemma 10.9
-- (`FourierMukaiTheory/Equivalence/{Generation,Induced}.lean`)
-- GL26 Propositions 10.5 and 10.12
-- (`FourierMukaiTheory/Equivalence/{Ascent,AdjointBaseChange}.lean`)

-- Closed points and field-valued points
-- (`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/ClosedPoints.lean`)
#print axioms DCAG.AlgebraicSpace.exists_isClosedPt_of_isClosed
#print axioms DCAG.AlgebraicSpace.isQuasiAffineHom_of_isAffineHom
#print axioms DCAG.AlgebraicSpace.Representative.isQuasiAffineHom_hom
#print axioms DCAG.AlgebraicSpace.exists_common_representative

-- Stacks 07UB for `D^+_coh`, `D^b_coh` (used for GL26 Lemma 5.15;
-- `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Coherence/`)

-- GL26 §9: Lemma 9.2 statement, Propositions 9.3, 9.6 from it
#print axioms DCAG.BaseChange.map_rightAdjointLaxMonoidal_μ_comp_counit
#print axioms DCAG.BaseChange.map_rightAdjointLaxMonoidal_ε_comp_counit
#print axioms DCAG.BaseChange.isMonoidal_mateEquiv
#print axioms DCAG.BaseChange.isMonoidal_conjugateEquiv
#print axioms DCAG.BaseChange.app_unit_comp_η_of_δ
#print axioms DCAG.BaseChange.isMonoidal_of_δ
#print axioms DCAG.BaseChange.pushPairing_eq_μ
#print axioms DCAG.BaseChange.bijective_whiskerRight_comp_iso
#print axioms DCAG.BaseChange.bijective_whiskerRight_whiskerLeft_comp
#print axioms DCAG.BaseChange.isIso_map_of_evaluation
#print axioms DCAG.BaseChange.map_contraction_comp
#print axioms DCAG.BaseChange.twistEvaluation_map
#print axioms DCAG.BaseChange.isIso_map_whiskerRight_of_isIso_map
#print axioms DCAG.BaseChange.mateEquiv_inv_trace
#print axioms DCAG.BaseChange.isIso_map_of_mates
#print axioms DCAG.BaseChange.bijective_map_evaluation
#print axioms DCAG.Examples.Elliptic.IsEllipticFibration
#print axioms DCAG.Examples.Elliptic.fibreIsScheme_isGenusOneCurve_iff
#print axioms DCAG.Examples.Elliptic.isEllipticFibration_iff
#print axioms DCAG.Examples.Elliptic.nonempty_shift_obj₃_iso_single_kernel
#print axioms DCAG.Examples.Elliptic.geometricallyConnected_of_geometricallyIrreducible
#print axioms DCAG.Examples.Elliptic.IsGenusOneCurve.isIso_globalSections
#print axioms DCAG.Examples.Elliptic.IsGenusOneCurve.isIntegral
#print axioms DCAG.Examples.Elliptic.isProper_of_isPullback
#print axioms DCAG.Examples.Elliptic.IsGenusOneCurve.of_isPullback
#print axioms DCAG.Examples.Elliptic.isGorensteinLocalRing_stalk_baseChange
#print axioms DCAG.Examples.Elliptic.isProper_yoneda_map_iff
#print axioms DCAG.Examples.Elliptic.isProper_of_fibre
#print axioms DCAG.Examples.Elliptic.IsEllipticFibration.exists_fibre
#print axioms DCAG.Examples.Elliptic.isGorenstein_of_fibre
-- GL26 Remark 2.6 (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/`),
-- and its statement

-- GL26 Definition C.3
-- (`FourierMukaiTheory/IntegralTransform/Kernels/Induced.lean`)
#print axioms DCAG.Examples.Elliptic.adjunctionEvaluationData
#print axioms DCAG.Examples.Elliptic.existsUnique_desc_of_isColimit
#print axioms DCAG.Examples.Elliptic.finite_of_adjunction
#print axioms DCAG.Examples.Elliptic.bounded_of_adjunction
#print axioms DCAG.Examples.Elliptic.res_distinguished

-- GL26 Proposition 5.12, naturality in `G`
#print axioms DCAG.RelativelyQuasiPerfect.internalHomStrength_naturality_right
#print axioms DCAG.RelativelyQuasiPerfect.comparison_naturality_right
#print axioms DCAG.RelativelyQuasiPerfect.tensorComparison_naturality_left
-- AxiomMath, the canonical map of Stacks 06YU commutes with the shifts in each variable
#print axioms CochainComplex.KFlatBifunctor.toTensorSecond_commShift
#print axioms CochainComplex.KFlatBifunctor.toTensorFirst_commShift
#print axioms DCAG.AlgebraicSpace.genCoaisle
#print axioms DCAG.AlgebraicSpace.DetectsBelowUniformly
#print axioms DCAG.AlgebraicSpace.eq_zero_of_shift
#print axioms DCAG.AlgebraicSpace.tStructureEquivalent_of_detectsBelowUniformly
#print axioms DCAG.AlgebraicSpace.bndFrom
#print axioms DCAG.AlgebraicSpace.triangEnvelope_le_bndFrom
#print axioms DCAG.AlgebraicSpace.detectsBelowUniformly_of_mem_triangEnvelope
#print axioms DCAG.BaseChange.canonical_iso_comp_id
#print axioms DCAG.BaseChange.pullPushData
#print axioms
    DCAG.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ
#print axioms
    DCAG.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
#print axioms DCAG.CategoricalPreliminaries.PullPushData.isIso_theta_vert_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.beta_vert_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.inv_theta_horiz_comp
#print axioms DCAG.CategoricalPreliminaries.PullPushData.beta_horiz_comp
#print axioms DCAG.Mates.resAdj
#print axioms DCAG.Mates.isIso_resTwoCell_iff
#print axioms DCAG.Mates.mateEquiv_resTwoCell
#print axioms DCAG.Mates.commShift_of_isLeftDerivedFunctor
#print axioms DCAG.Mates.commShift_whiskerRight_comp_whiskerLeft_comp_whiskerRight
#print axioms DCAG.Mates.commShift_conjugateEquiv
#print axioms DCAG.Mates.commShift_mapHomotopyCategoryId
#print axioms DCAG.Mates.commShift_res_to_comp
#print axioms DCAG.Mates.commShift_res_to_id
#print axioms DCAG.Mates.commShift_res_unit
#print axioms DCAG.Mates.liftMonoidal
#print axioms DCAG.Mates.liftMonoidal_μ_hom
#print axioms DCAG.Mates.liftBraided
-- AxiomMath, the derived tensor data: the compatibility with shifts and its transports
#print axioms CategoryTheory.Localization.commShift₂Int_of_lifting₂
#print axioms DCAG.SheafOfModules.toTensorCurried_commShift₂Int
#print axioms CochainComplex.KFlatBifunctor.comparisonRight_commShift_left
#print axioms CochainComplex.KFlatBifunctor.comparisonRight_commShift_right
#print axioms DCAG.AlgebraicSpace.exists_isClosedPt_mem_closure
-- Weak approximability of `D_{V(I)}(A)`
-- (`library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/`)
#print axioms DCAG.CategoricalPreliminaries.isClosedUnderColimitsOfShape_coreflective
#print axioms
    DCAG.WeakApproximability.Affine.preservesColimitsOfShape_ι_derivedPowerTorsionProperty
-- The derived category of a ring
-- (`library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/`)
#print axioms DCAG.WeakApproximability.Affine.isZeroDetecting_singleFunctor_regularModule
#print axioms DCAG.WeakApproximability.Affine.singleFunctor_regularModule_mem_le_zero
#print axioms DCAG.WeakApproximability.Affine.singleFunctor_regularModule_hom_eq_zero
#print axioms DCAG.WeakApproximability.Affine.eventuallyHomZero_singleFunctor_regularModule
#print axioms DCAG.WeakApproximability.Affine.instHasCoproductsDerivedCategory
#print axioms DCAG.WeakApproximability.Affine.isCompactAb_singleFunctor_regularModule
#print axioms DCAG.WeakApproximability.Affine.isCompactAb_iff_isPerfect
#print axioms DCAG.WeakApproximability.Affine.le_zero_eq_coprod_shiftTail_regularModule
#print axioms DCAG.WeakApproximability.Affine.exists_approximation_triangle
#print axioms DCAG.WeakApproximability.Affine.compactHomZeroAtTop
#print axioms DCAG.WeakApproximability.Affine.weakApproximationData
#print axioms DCAG.WeakApproximability.Affine.isWeaklyApproximable_derivedCategory
#print axioms DCAG.WeakApproximability.Affine.inPreferredClass_tStructure
-- `D_QCoh(𝒪_X)` at the spelling `X.Modules`
#print axioms
    DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.instIsTriangulatedDerivedCategoryBModules
#print axioms
    DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.instIsClosedUnderIsomorphismsDerivedCategoryBModules
-- the modules of the small étale ringed topos
#print axioms AlgebraicGeometry.Space.sheafOfModules_ringedToposStructureRingSheaf
-- `D_{V(I)}(A)` with its standard `t`-structure and its coreflectivity
#print axioms Dualizing.instIsStableUnderRetractsDerivedPowerTorsionProperty
#print axioms
    DCAG.WeakApproximability.Affine.instHasInducedTStructureDerivedPowerTorsionProperty
#print axioms DCAG.WeakApproximability.Affine.instCoreflectiveιDerivedPowerTorsionProperty
-- Transport of span transforms
-- (`FourierMukaiTheory/IntegralTransform/Transport.lean`)
#print axioms DCAG.IntegralTransform.pullEquivOfIsIso
#print axioms DCAG.IntegralTransform.instIsIsoUnitPullPushAdj
#print axioms DCAG.IntegralTransform.pullPushIsoOfIsIso
#print axioms DCAG.IntegralTransform.pullTensorRightIso
#print axioms DCAG.IntegralTransform.spanTransformPullIso
#print axioms DCAG.IntegralTransform.spanTransformIsoTransformOverSymm
-- Smooth morphisms of algebraic spaces tested on points, [GL26b] §5
-- (`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Smooth.lean`)
#print axioms DCAG.AlgebraicSpace.isSmoothHom_pullback_snd
#print axioms DCAG.AlgebraicSpace.isRegularSpace_of_isSmoothHom
#print axioms DCAG.AlgebraicSpace.isSmoothHom_pullback_snd_comp_iff
#print axioms DCAG.AlgebraicSpace.exists_etale_chart_pullback
#print axioms DCAG.AlgebraicSpace.exists_chart_pullback_hom
#print axioms DCAG.AlgebraicSpace.smooth_fiberToSpecResidueField_of_forall_representative
#print axioms DCAG.AlgebraicSpace.isSmoothHom_of_forall_representative
#print axioms DCAG.AlgebraicSpace.smooth_of_smooth_of_common_representative
#print axioms DCAG.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents
#print axioms DCAG.AlgebraicSpace.isSmoothHom_tfae
#print axioms DCAG.AlgebraicSpace.isRegular_pullback_of_isRegularSpace_pullback
#print axioms DCAG.AlgebraicSpace.isSmoothHom_of_forall_isRegularSpace_pullback
#print axioms DCAG.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback
#print axioms DCAG.AlgebraicSpace.isSmoothHom_id
#print axioms DCAG.AlgebraicSpace.isFlatHom_id
#print axioms DCAG.AlgebraicSpace.isLocallyOfFinitePresentationHom_id
#print axioms DCAG.AlgebraicSpace.isRegularSpace_fieldSpace
-- The regular locus of algebraic spaces and the site's local rings, [GL26b] §5
-- (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Regularity/Regular.lean`,
-- `library/SchemeTheory/TopologiesOnSchemes/`)
#print axioms AlgebraicGeometry.BigFppfSite.contains_spec_of_cardinalMk_le
#print axioms AlgebraicGeometry.BigFppfSite.contains_spec_residueField
#print axioms DCAG.AlgebraicSpace.isDecentSpace_of_isNoetherianSpace
#print axioms IsLocalization.AtPrime.isRegularLocalRing
#print axioms AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_of_specializes
#print axioms DCAG.AlgebraicSpace.isRegularAt_of_specializes
#print axioms DCAG.AlgebraicSpace.isRegularSpace_iff_forall_isRegularAt
#print axioms DCAG.AlgebraicSpace.isRegularSpace_iff_forall_isClosedPt
-- Thick envelopes along triangulated functors
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_map_le
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_singleton_biprod

-- Lan26l, Notation 4.1 and Lemma 4.2: the tensor product over the right action, its unit, the
-- operators of the self-extensions of the diagonal bimodule and the graded module they give.
#print axioms CochainComplex.DerivedTensor.instLinearFlipObjCanonicalDerivedTensorProductFunctor
#print axioms DCAG.CompleteIntersection.bimoduleTensor
#print axioms DCAG.CompleteIntersection.instCommShift₂IntBimoduleTensor
#print axioms DCAG.CompleteIntersection.bimoduleTensorDiagonalIso
#print axioms DCAG.CompleteIntersection.instCommShiftBimoduleTensorDiagonalIsoHom
#print axioms DCAG.CompleteIntersection.diagonalExtOperator
#print axioms DCAG.CompleteIntersection.diagonalExtOperator_comm
#print axioms DCAG.CompleteIntersection.includeRight_smul_ext_diagonalModule
#print axioms DCAG.CompleteIntersection.diagonalExtSMul
#print axioms DCAG.CompleteIntersection.diagonalExtSMul_comm
#print axioms DCAG.CompleteIntersection.instModuleSymmetricAlgebraExt
#print axioms DCAG.CompleteIntersection.ι_smul_of_diagonalExt
#print axioms DCAG.CompleteIntersection.gradedSMul_symmetricAlgebraExt
#print axioms DCAG.CompleteIntersection.eq_instModuleSymmetricAlgebraExt
#print axioms DCAG.CompleteIntersection.free_diagonalBarResolution_X
#print axioms DCAG.CompleteIntersection.diagonalBarResolutionXIso
#print axioms DCAG.CompleteIntersection.barTermEquiv_barD
#print axioms DCAG.CompleteIntersection.tmul_smul_tprod
#print axioms DCAG.CompleteIntersection.extendDiagonalBarResolutionXIso
#print axioms DCAG.CompleteIntersection.extensionBarResolutionXIso
#print axioms DCAG.CompleteIntersection.free_extensionBarResolution_X
#print axioms DCAG.CompleteIntersection.outerTensorBimoduleEquiv_tmul_smul
#print axioms DCAG.CompleteIntersection.extendTensorPowerBimoduleMapIso_hom_mk

-- Lan26l, Remark 4.3: the two-sided bar resolution, the base change of the diagonal bimodule
-- and its cohomology in degree zero.
#print axioms DCAG.CompleteIntersection.diagonalBarResolution
#print axioms DCAG.CompleteIntersection.diagonalBaseChange
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeIsoBarComplex
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeHomologyZeroIso
#print axioms DCAG.CompleteIntersection.extensionBarResolution
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeHomologyIsoTor
#print axioms DCAG.CompleteIntersection.d_mk_barTwo_left
#print axioms DCAG.CompleteIntersection.d_mk_barTwo_right
#print axioms DCAG.CompleteIntersection.cotangentToHomology
#print axioms DCAG.CompleteIntersection.homologyOneToCotangent_bijective
#print axioms DCAG.CompleteIntersection.homologyOneToCotangent_class
#print axioms DCAG.CompleteIntersection.instIsIsoCotangentToHomology
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeHomologyNegOneIso
#print axioms DCAG.CompleteIntersection.conormalTruncationTriangle_distinguished
#print axioms DCAG.CompleteIntersection.conormalConnectingHom
#print axioms DCAG.CompleteIntersection.conormalExtClass
#print axioms DCAG.CompleteIntersection.diagonalBarObjMap_barOne
#print axioms DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap
#print axioms DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap_zero
#print axioms DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap_negOne
#print axioms DCAG.CompleteIntersection.conormalConnectingHom_comp_map
#print axioms DCAG.CompleteIntersection.conormalConnectingHom_comp_squareMap
#print axioms DCAG.CompleteIntersection.hypersurfaceResolution
#print axioms DCAG.CompleteIntersection.isGE_diagonalBaseChange
#print axioms Algebra.Extension.equivCotangent
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeRestrictIso
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeRestrictRightIso
#print axioms DCAG.CompleteIntersection.exists_barComplex_twoActions
#print axioms DCAG.CompleteIntersection.exact_torOne_kerTensorToRing
#print axioms DCAG.CompleteIntersection.torOneSquareMap_class
#print axioms DCAG.CompleteIntersection.homologyIsoTor_diagonalBaseChangeSquareMap
#print axioms DCAG.CompleteIntersection.torOneKerTensorIso_torOneSquareMap
#print axioms DCAG.CompleteIntersection.kerTensorCotangentIso_kerTensorSquareMap
#print axioms DCAG.CompleteIntersection.kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor
#print axioms DCAG.CompleteIntersection.homologyπ_eq_of_iCycles_eq
#print axioms DCAG.CompleteIntersection.hypersurfaceTriangle_distinguished
#print axioms DCAG.CompleteIntersection.hypersurfaceTriangle_mor₃
#print axioms DCAG.CompleteIntersection.hypersurfaceTensorTriangle_distinguished
#print axioms DCAG.CompleteIntersection.hypersurfaceTensorTriangle_mor₃
#print axioms CochainComplex.DerivedExtensionScalars.extensionIsoOfKFlat_hom_comp_counit
#print axioms DCAG.CompleteIntersection.bimoduleTensorComplexIso_hom_naturality
#print axioms DCAG.CompleteIntersection.bimoduleTensorComplexIso_hom_comp_diagonal
#print axioms CochainComplex.ExtendScalars.tensorOverIsoRestrictTensor
#print axioms DCAG.CompleteIntersection.isIso_bimoduleTensorToRightTensor_app_app
#print axioms CategoryTheory.ProjectiveResolution.homologyMap_mapAugmentation
#print axioms DCAG.CompleteIntersection.hypersurfaceTriangle_mor₂
#print axioms CochainComplex.ExtendScalars.extendScalarsMonoidalIso_inv_f_mk
#print axioms CochainComplex.ExtendScalars.extendRestrictTensorIso_hom_naturality
#print axioms CochainComplex.ExtendScalars.extendRestrictTensorIso_hom_f_mk
#print axioms CochainComplex.ExtendScalars.isIso_restrictTensorTranspose_single
#print axioms CochainComplex.ExtendScalars.quasiIso_restrictTensorMap
#print axioms CochainComplex.ExtendScalars.kFlat_restrictTensor
#print axioms DCAG.CompleteIntersection.kFlat_extensionBarTensor
#print axioms DCAG.CompleteIntersection.quasiIso_extensionBarTensorAugmentation
#print axioms DCAG.CompleteIntersection.homEquiv_symm_extensionBarTensorAugmentation
#print axioms CochainComplex.ExtendScalars.derivedExtendRestrictTensorIso
#print axioms CochainComplex.ExtendScalars.derivedExtendRestrictTensorIso_comparison
#print axioms DCAG.CompleteIntersection.selfTensorAssocIso
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeTensorIso
#print axioms DCAG.CompleteIntersection.exists_iso_diagonalBaseChange_tensor
#print axioms DCAG.CompleteIntersection.exists_distinguished_counit
#print axioms DCAG.CompleteIntersection.exact_diagonalExtSMul_shiftedHomMap
#print axioms CochainComplex.ExtendScalars.restrictTensor_hom_ext
#print axioms CochainComplex.ExtendScalars.restrictTensorChangeNatIso
#print axioms CochainComplex.ExtendScalars.restrictTensorAssocNatIso
#print axioms CochainComplex.ExtendScalars.isIso_derivedRestrictTensorComparison_app_app
#print axioms CochainComplex.ExtendScalars.isIso_derivedBimoduleCompComparison_app_app
#print axioms CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso
#print axioms CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso_comparison
#print axioms CochainComplex.DerivedExtensionScalars.isIso_extendScalarsComparison_app
#print axioms DCAG.CompleteIntersection.isPushout_tripleTensor
#print axioms CochainComplex.ExtendScalars.restrictTensorLeftActionIso_hom_f_mk
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorToComplex
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorAssocIsoLeftHom
#print axioms DCAG.CompleteIntersection.bimoduleCompositionComplexIso
#print axioms DCAG.CompleteIntersection.algebraTensorAssocIso
#print axioms DCAG.CompleteIntersection.instCommShiftAlgebraTensorAssocIsoLeftHom
#print axioms DCAG.CompleteIntersection.bimoduleTensorAssocIso
#print axioms CochainComplex.ExtendScalars.restrictTensorAssocIso_hom_comp_unit
#print axioms CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso_hom_comp_unit
#print axioms DCAG.CompleteIntersection.bimoduleCompositionUnitIso
#print axioms DCAG.CompleteIntersection.algebraTensorAssocIso_hom_comp_unit
#print axioms CochainComplex.ExtendScalars.extendRetractComplexIso_hom_f_mk
#print axioms CochainComplex.DerivedExtensionScalars.instCommShiftTotalDerivedExtensionScalarsAdjunction
#print axioms DCAG.CompleteIntersection.isPushout_tensorSquareMap
#print axioms DCAG.CompleteIntersection.instIsIsoDiagonalExtendHom
#print axioms CochainComplex.ExtendScalars.derivedBimoduleCompExtendIso_hom_app_comp_comparison
#print axioms DCAG.CompleteIntersection.leftTensorIso
#print axioms DCAG.CompleteIntersection.rightTensorIso
#print axioms DCAG.CompleteIntersection.bimoduleExtendIsoTwoSidedTensor
#print axioms DCAG.CompleteIntersection.instIsIsoTwoSidedLocalizationDiagonalShift
#print axioms CochainComplex.KFlatBifunctor.commShift_of_comp_eq_of_kFlat
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedExtendRestrictTensorIsoHom
#print axioms CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorChangeRightIsoHom
#print axioms DCAG.DerivedExtensionScalarsComp.instCommShiftDerivedExtensionScalarsCompIsoHom
#print axioms CochainComplex.DerivedExtensionScalars.isIso_unit_app_retractComplex
#print axioms DCAG.CompleteIntersection.twoSidedAssociator
#print axioms DCAG.CompleteIntersection.instCommShiftTwoSidedLocalization
#print axioms DCAG.CompleteIntersection.localizedMorphism_eq
#print axioms DCAG.CompleteIntersection.extendScalars_map_diagonalOperator_localizedMorphism
#print axioms CochainComplex.ExtendScalars.instCommShiftRestrictTensorChangeNatIsoHom
#print axioms DerivedCategory.liftNatIso
#print axioms DCAG.CompleteIntersection.bimoduleTensorComplexNatIso
#print axioms DCAG.CompleteIntersection.bimoduleTensorChangeIso
#print axioms DCAG.CompleteIntersection.bimoduleTensorUnit_eq_unit
#print axioms DCAG.CompleteIntersection.map_diagonalOperator_comp_commShiftIso
#print axioms DCAG.CompleteIntersection.map_diagonalExtOperator_conormalExtClass
#print axioms IsRegularRing.exists_forall_hasProjectiveDimensionLE
#print axioms DCAG.Perfect.isPerfect_of_isRegularRing
#print axioms DCAG.Perfect.exists_iso_Q_obj_of_isField
#print axioms DCAG.Perfect.finite_directSum_hom_of_isRegularRing
#print axioms DerivedCategory.twoStepTriangle_distinguished
#print axioms DerivedCategory.homologyTruncGEIso_inv_naturality
#print axioms DerivedCategory.twoStepConnectingHom_naturality
#print axioms DCAG.CompleteIntersection.conormalExtClass_comp_map
#print axioms Algebra.Extension.conormalBasis_coord_conormalClass
#print axioms DerivedCategory.derivedCategoryBBounded_restrictScalars
#print axioms DCAG.CompleteIntersection.exists_finset_span_ext_eq_top
#print axioms DCAG.CompleteIntersection.exists_finite_mvPolynomial_ext
#print axioms DCAG.CompleteIntersection.gradedSMul_extModuleOfClasses
#print axioms DCAG.CompleteIntersection.exists_exact_diagonalExtSMul_quotientXSq
#print axioms DCAG.CompleteIntersection.exists_finite_mvPolynomial_ext_quotientXSq
#print axioms DCAG.CompleteIntersection.exists_map_diagonalExtOperator_eq_twoVariables
#print axioms DCAG.CompleteIntersection.exists_finset_span_ext_eq_top_twoVariables
#print axioms DCAG.CompleteIntersection.exists_kFlat_bimoduleTensorUnit_comp_map
#print axioms DCAG.CompleteIntersection.bimoduleTensorChangeIso_hom_app_comp_commShiftIso
#print axioms CategoryTheory.Functor.mapDerivedCategory_map_eq_zero_of_projective
#print axioms DCAG.CompleteIntersection.restrictScalars_map_conormalConnectingHom
#print axioms DCAG.CompleteIntersection.subsingleton_ext_two_cotangent
#print axioms DCAG.CompleteIntersection.exists_section_conormalTruncationTriangle
-- (`SingularityTheory/CompleteIntersection/ConormalTriangleCharacterization.lean`):
#print axioms DCAG.CompleteIntersection.homologyFunctor_map_conormalTruncationTriangle_mor₁
#print axioms DCAG.CompleteIntersection.homologyFunctor_map_conormalTruncationTriangle_mor₂
#print axioms DCAG.CompleteIntersection.exists_barComplex_conormalTruncationTriangle
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeHomologyIsoTor_hom_tmul_smul
#print axioms DCAG.Perfect.exists_hasProjectiveDimensionLT_of_isPerfectModule
#print axioms DCAG.CompleteIntersection.isPerfect_diagonal_of_conormalConnectingHom_eq_zero
#print axioms DCAG.CompleteIntersection.conormalConnectingHom_quotientXSq_ne_zero
#print axioms CategoryTheory.Functor.exists_section_twoStepTriangle_of_iso_mapDerivedCategory
#print axioms DCAG.CompleteIntersection.not_essImage_diagonalBaseChangeTruncGE_quotientXSq
#print axioms CategoryTheory.Functor.twoStepConnectingHom_naturality
#print axioms CategoryTheory.Functor.homologyFunctor_map_extendToMapDerivedCategory
#print axioms DerivedCategory.instCommShiftBifunctorTransportIsoHom
#print axioms DerivedCategory.bifunctorTransportIso_naturality
#print axioms DerivedCategory.commShift_bifunctorTransportRight
#print axioms DerivedCategory.instCommShiftRightDerivedSquareIsoHom

-- adjoints of the inclusion of the kernel of an exact functor
#print axioms CategoryTheory.Adjunction.isLeftAdjoint_of_essImage_eq_kernel
#print axioms CategoryTheory.Adjunction.isLeftAdjoint_of_essImage_eq_kernel_of_adjunction
-- `library/Preliminaries/MoreOnAlgebra/Koszul/DerivedKoszul.lean`
#print axioms DCAG.Koszul.Truncation.isIPowerTorsion_homology_derivedKoszul
#print axioms DCAG.Koszul.Truncation.derivedKoszul_pow_mem
-- `library/Preliminaries/HomologicalAlgebra/StupidTruncation.lean`
#print axioms CochainComplex.isColimitStupidTruncCocone
#print axioms IsLocalRing.not_hasProjectiveDimensionLT_of_range_le_smul_top
#print axioms Module.Basis.not_hasProjectiveDimensionLT_quotient_span_singleton
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeIsoDouble
#print axioms DCAG.CompleteIntersection.diagonalBaseChangeQuotientXSqIso
#print axioms DCAG.CompleteIntersection.isPerfect_diagonalBaseChange_quotientXSq
#print axioms DCAG.CompleteIntersection.exists_algEquiv_tensor_quotientXSq
#print axioms DCAG.CompleteIntersection.exists_minimalResolution_of_ker_eq_span_X_sq
-- `library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/ModuleDerivedCategory.lean`
#print axioms DCAG.WeakApproximability.Affine.exists_isLE_and_hom_eq_zero_of_isPerfect
#print axioms DCAG.WeakApproximability.Affine.isCompactAb_of_isPerfect
-- `library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/SupportedApproximation.lean`
#print axioms DCAG.WeakApproximability.Affine.isCompactAb_supportedKoszul
#print axioms DCAG.WeakApproximability.Affine.isZeroDetecting_supportedKoszul
#print axioms DCAG.WeakApproximability.Affine.exists_supportedKoszul_mem_le_and_hom_eq_zero
#print axioms DCAG.WeakApproximability.Affine.exists_derivedKoszul_pow_factorization
#print axioms DCAG.WeakApproximability.Affine.exists_factorization_sigmaDesc
#print axioms DCAG.WeakApproximability.Affine.exists_h0_epi_supportedKoszul
#print axioms DCAG.WeakApproximability.Affine.exists_weakApproximationData_supportedKoszul
-- `library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/SupportedTStructure.lean`
#print axioms DCAG.WeakApproximability.Affine.exists_supported_triangle_of_h0_epi
#print axioms DCAG.WeakApproximability.Affine.powerTorsionStandardTStructure
-- `library/TriangulatedCategories/WeakApproximability/CoprodOfComplexes.lean`
#print axioms DCAG.WeakApproximability.coprod_Q_stupidTrunc
#print axioms DCAG.WeakApproximability.coprod_Q_coproductComplex
#print axioms DCAG.WeakApproximability.coprod_Q_pt_of_telescope
#print axioms DCAG.WeakApproximability.coprod_Q_obj_projective_of_isStrictlyLE_zero
-- `library/TriangulatedCategories/WeakApproximability/CoreflectiveSubcategory.lean`
#print axioms DCAG.WeakApproximability.coprod_le_of_coreflective
#print axioms DCAG.WeakApproximability.coprod_inverseImage_ι
#print axioms DCAG.WeakApproximability.inverseImage_ι_shiftInterval
#print axioms DCAG.WeakApproximability.homZeroLeft_shift_obj
-- `Scheme/WeakApproximability/SupportedWeakApproximability.lean`
#print axioms DCAG.WeakApproximability.Affine.exists_weakApproximationData_of_fg

-- Separatedness of quasi-affine morphisms; Gorenstein morphisms on étale charts
#print axioms DCAG.AlgebraicSpace.IsQuasiAffineHom.isSeparated
#print axioms AlgebraicGeometry.Space.isGorenstein_iff_forall_isGorensteinAt_of_charts
-- a cohomologically bounded below object lies in D^+
-- (`library/Preliminaries/DerivedCategories/BoundedBelow.lean`):
#print axioms DerivedCategoryB.plus_of_isBoundedBelow
-- Depth and dimension of the local rings of an algebraic space ([Lan26k, 3.3, 3.4])
#print axioms AlgebraicGeometry.Space.localRingDepth
#print axioms AlgebraicGeometry.Space.depth_stalk_eq_and_ringKrullDim_stalk_eq
#print axioms AlgebraicGeometry.Space.localRingDepth_eq_of_chartPoint
#print axioms AlgebraicGeometry.Space.localRingDepth_ne_top
-- Lan26k Section 2 (`AlgebraicSpace/Dimension/`):
#print axioms DCAG.AlgebraicSpace.isClosed_singleton_of_chartPoint
#print axioms DCAG.AlgebraicSpace.isGreatest_dimensionAtPoint_yonedaSpace
#print axioms DCAG.AlgebraicSpace.isEquidimensional_yonedaSpace_iff
#print axioms DCAG.AlgebraicSpace.isEquidimensional_iff_of_isDecentSpace
#print axioms DCAG.AlgebraicSpace.topologicalKrullDim_le_dimension
#print axioms DCAG.AlgebraicSpace.topologicalKrullDim_eq_dimension_of_surjective
#print axioms DCAG.AlgebraicSpace.isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint
#print axioms DCAG.AlgebraicSpace.exists_isClosedPt_and_ringKrullDim_stalk_eq
#print axioms DCAG.AlgebraicSpace.isDecentSpace_and_isLocallyOfFiniteType
-- Lan26k 6.1 to 6.4 (`AlgebraicSpace/CohenMacaulay/`):
#print axioms DCAG.AlgebraicSpace.isCohenMacaulayAt_iff_of_chartPoint
#print axioms DCAG.AlgebraicSpace.isCohenMacaulayAt_iff_hasPropertyAtPoint
#print axioms DCAG.AlgebraicSpace.isOpen_isCohenMacaulayAt
#print axioms DCAG.AlgebraicSpace.isCohenMacaulay_iff_forall_isClosedPt
#print axioms DCAG.AlgebraicSpace.isGreatest_localRingDepth_dimension
-- Lan26k Lemmas 6.13 and 6.14
-- (`AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/CohenMacaulay/Equidimensional.lean`):
#print axioms DCAG.AlgebraicSpace.dimension_eq_and_isEquidimensional
#print axioms DCAG.AlgebraicSpace.isEquidimensional_of_isCohenMacaulay
-- Cohen–Macaulay spaces and depths at closed points, étale locality, open immersions on points
-- ([Lan26k, Proposition 6.15, proof])
#print axioms DCAG.AlgebraicSpace.localRingDimension_eq_dimensionAtPoint_of_isClosedPt
#print axioms DCAG.AlgebraicSpace.isCohenMacaulay_and_isEquidimensional_iff
#print axioms DCAG.AlgebraicSpace.localRingDepth_ptsMap_of_isEtale
#print axioms DCAG.AlgebraicSpace.isCohenMacaulayAt_ptsMap_iff_of_isEtale
#print axioms DCAG.AlgebraicSpace.isOpenEmbedding_ptsMap_of_isOpenImmersion
#print axioms DCAG.AlgebraicSpace.connectedSpace_pts_of_range_ptsMap_eq
-- Dimension and Cohen–Macaulayness along flat morphisms ([Lan26k, Corollary 1.4 (4), (5), proof])
#print axioms AlgebraicGeometry.topologicalKrullDim_eq_iSup_add_topologicalKrullDim_fiber_of_flat
#print axioms AlgebraicGeometry.isMaximalCohenMacaulay_stalk_iff_of_flat
#print axioms AlgebraicGeometry.forall_isMaximalCohenMacaulay_stalk_iff_of_flat
#print axioms DCAG.AlgebraicSpace.isCohenMacaulay_iff_forall_stalk
#print axioms DCAG.AlgebraicSpace.exists_chart_and_forall_fibre_chart
#print axioms DCAG.AlgebraicSpace.dimension_eq_iSup_add_dimension_fibre
#print axioms DCAG.AlgebraicSpace.isCohenMacaulay_iff_forall_fibre

-- [GL26, Lemma 2.13]: the canonical isomorphism of Stacks 0D6E
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/BaseChange/PushComp.lean`,
-- `PullPush.lean`)
#print axioms DCAG.BaseChange.canonicalPushComp
#print axioms DCAG.BaseChange.conjugateEquiv_pullComp_hom
#print axioms DCAG.BaseChange.canonicalPushComp_assoc
#print axioms DCAG.BaseChange.pullPseudofunctor_pushComp

-- Exact functors and adjunctions on Verdier quotients
-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientAdjunction.lean`)
#print axioms CategoryTheory.ObjectProperty.trW_iff_isIso_map
#print axioms CategoryTheory.Functor.isTriangulated_mapVerdierQuotient
#print axioms CategoryTheory.Adjunction.mapVerdierQuotient
#print axioms CategoryTheory.Adjunction.mapVerdierQuotient_unit_app
#print axioms CategoryTheory.Adjunction.mapVerdierQuotient_counit_app
#print axioms CategoryTheory.Adjunction.full_and_faithful_mapVerdierQuotient_iff
#print axioms CategoryTheory.Adjunction.full_and_faithful_mapVerdierQuotient_rightAdjoint_iff

-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientFullyFaithful.lean`)
#print axioms CategoryTheory.Functor.exists_trW_map_comp_eq
#print axioms CategoryTheory.Functor.full_and_faithful_of_exists_fac
#print axioms CategoryTheory.Adjunction.isTriangulated_and_isStableUnderRetracts_coneMem_unit
#print axioms CategoryTheory.Adjunction.isTriangulated_and_isStableUnderRetracts_coneMem_counit

-- Quasi-excellent schemes
-- (`library/SchemeTheory/MorphismsOfSchemes/QuasiExcellentEtale.lean`)
#print axioms IsGRing.of_faithfullyFlat_of_etale
#print axioms AlgebraicGeometry.Scheme.IsJ2.of_etale_of_surjective
#print axioms AlgebraicGeometry.isLocal_isQuasiExcellentScheme_etale
#print axioms CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff
-- Cohen–Macaulay spaces and depths at closed points, étale locality, open immersions on points
-- ([Lan26k, Proposition 6.15, proof])
-- [GL26, Lemma 2.13]: the canonical isomorphism of Stacks 0D6E
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/BaseChange/PushComp.lean`,
-- `PullPush.lean`)

-- [Lan26m] direct images along a proper morphism
-- (`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Birational/Defs.lean`):
#print axioms DCAG.AlgebraicSpace.IsBirationalHom
-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientLift.lean`):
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
-- (`library/Preliminaries/DerivedCategories/TruncationExactFunctor.lean`):
#print axioms CategoryTheory.Functor.isIso_truncLE_map_mapDerivedCategory_map_truncLEι
#print axioms CategoryTheory.Functor.isIso_truncGE_map_mapDerivedCategory_map_truncGEπ
#print axioms CategoryTheory.Functor.mapDerivedCategoryTruncLEIso
#print axioms CategoryTheory.Functor.mapDerivedCategoryTruncGEIso
-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientEquivalence.lean`):
#print axioms CategoryTheory.Functor.isLocalization_comp_trW
#print axioms CategoryTheory.Functor.isEquivalence_mapVerdierQuotient
#print axioms CategoryTheory.Functor.kernel_eq_inverseImage_kernel_of_iso
#print axioms CategoryTheory.Functor.exists_isEquivalence_liftVerdierQuotient_iso
#print axioms CategoryTheory.Functor.isEquivalence_liftVerdierQuotient
-- (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/EquivalenceOn.lean`):
#print axioms DCAG.Mates.isEquivalenceOn_of_le
#print axioms DCAG.Mates.isIso_map_iff_of_isEquivalenceOn
#print axioms DCAG.Mates.isZero_obj_iff_of_bijective_map
#print axioms DCAG.Mates.isZero_obj_iff_of_isEquivalenceOn
#print axioms DCAG.Mates.prop_iff_of_isEquivalenceOn
#print axioms DCAG.Mates.isIso_mate_app_of_isEquivalenceOn
#print axioms DCAG.Mates.isIso_unit_app_iff_of_isEquivalenceOn
-- (`library/TriangulatedCategories/VerdierLocalization/RetractClosure.lean`):
#print axioms CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_distTriang_zero
#print axioms CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_distTriang_map
#print axioms CategoryTheory.ObjectProperty.retractClosure_iff_exists_isoClosure_biprod
#print axioms CategoryTheory.ObjectProperty.isLeast_retractClosure
#print axioms CategoryTheory.ObjectProperty.isRetractDense_iff_eq_top_of_isLeast
#print axioms CategoryTheory.ObjectProperty.prop_biprod_shift_of_prop_biprod
#print axioms CategoryTheory.ObjectProperty.IsRetractDense.prop_biprod_shift
-- (`library/TriangulatedCategories/VerdierLocalization/FullOfQuotient.lean`):
#print axioms CategoryTheory.Functor.exists_map_eq_of_map_comp_eq
#print axioms CategoryTheory.Functor.full_of_full_of_isLocalization_trW
#print axioms CategoryTheory.Functor.full_and_faithful_of_full_of_isLocalization_trW
-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientPreimage.lean`):
#print axioms CategoryTheory.Functor.isEquivalence_mapVerdierQuotient_of_isEquivalence
-- (`library/TriangulatedCategories/VerdierLocalization/VerdierQuotientRoofs.lean`):
#print axioms CategoryTheory.Functor.exists_map_eq_and_map_eq
#print axioms CategoryTheory.Functor.full_of_forall_exists_roof
#print axioms CategoryTheory.Functor.isInvertedBy_trW_comp_Q
#print axioms CategoryTheory.Functor.isZero_obj_of_prop_obj
-- (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleSheafify.lean`):
#print axioms AlgebraicGeometry.Space.SmallEtale.instHasSheafifyAddCommGrpCat
-- (`library/Preliminaries/DerivedCategories/ConeHomology.lean`):
#print axioms DerivedCategory.mono_homologyFunctor_map_hom₃
-- (`library/Preliminaries/DerivedCategories/HomAcyclic.lean`):
#print axioms DerivedCategory.nonempty_hom_shift_equiv
-- (`library/Preliminaries/Categories/Limits/SigmaDesc.lean`):
#print axioms CategoryTheory.Limits.isIso_map_sigmaDesc_of_isZero
