/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the modules of `DerivedCategoriesAndAlgebraicGeometryFull` on equivalences of
derived categories of schemes

The `#print axioms` lines of the declarations of the modules of
`library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean` for
[Bal09, Theorem 7.13]; each must report only `propext`, `Classical.choice` and `Quot.sound`.  It
needs the full AxiomMath build.
-/

-- Perfect complexes and morphisms into the residue fields of closed points
-- (`Scheme/DerivedCategoriesOfSchemes/Perfect/HomClosedPoints.lean`)
#print axioms DerivedCategory.isZero_homology_of_subsingleton_hom_shift
#print axioms
    AlgebraicGeometry.Scheme.Modules.isPerfect_of_forall_hom_pushforward_residueField_shift
-- (`Scheme/DerivedCategoriesOfVarieties/PerfectOfHomBounded.lean`)
#print axioms AlgebraicGeometry.Scheme.Modules.isPerfect_iff_forall_hom_shift
#print axioms AlgebraicGeometry.Scheme.Modules.isPerfect_obj_of_adjunction
#print axioms AlgebraicGeometry.Scheme.Modules.isPerfect_obj_iff_of_isEquivalence

-- Direct images of high twists, the resolution of the diagonal, Beilinson's resolution and bounds
-- for the image of a functor: [Bal09, Lemmas 6.1 to 6.5 and 7.2]
#print axioms CategoryTheory.Functor.nonempty_homology_obj_iso_of_acyclic_homology
#print axioms AlgebraicGeometry.exists_nonempty_homology_derivedPushforward_iso
#print axioms AlgebraicGeometry.exists_nonempty_homology_twistedPushforward_iso
#print axioms AlgebraicGeometry.exists_isZero_homology_twistedPushforward_iff
#print axioms AlgebraicGeometry.exists_isZero_homology_fourierMukai_tensorPowModule_iff
#print axioms AlgebraicGeometry.nonempty_diagonalResolution_of_isAmple
#print axioms AlgebraicGeometry.isZero_homology_derivedPushforward_of_subsingleton_hom
#print axioms AlgebraicGeometry.exists_isZero_homology_of_subsingleton_hom_twist
#print axioms exteriorPower.tensorToTensorSymmetricPower_ιMulti_tmul
#print axioms exteriorPower.bijective_tensorToTensorSymmetricPower
#print axioms SheafOfModules.nonempty_exteriorPower_sheafTensor_iso
#print axioms CommRingCat.exists_ringEquiv_mvPolynomial_of_isPushout
#print axioms CommRingCat.ker_eq_span_sub_of_isPushout
#print axioms CommRingCat.isKoszulRegular_sub_of_isPushout
#print axioms AlgebraicGeometry.exists_basis_stalk_coordinateKernel
#print axioms AlgebraicGeometry.nonempty_exteriorPowerResolution_pairing
#print axioms AlgebraicGeometry.nonempty_exteriorPowerResolution_diagonal
#print axioms AlgebraicGeometry.exists_ringEquiv_ratio_projectiveSpaceCoordSection
#print axioms AlgebraicGeometry.exists_beilinsonResolution
#print axioms AlgebraicGeometry.exists_forall_coherent_mem_twistTower
#print axioms AlgebraicGeometry.exists_isZero_homology_functor_obj_of_isClosedImmersion
#print axioms AlgebraicGeometry.exists_isZero_homology_functor_obj_of_isAmple
#print axioms AlgebraicGeometry.exists_isZero_homology_functor_obj_of_isAmple_of_boundedCoherent

-- The external products of a resolution of the diagonal: vanishing of negative `Ext`, Postnikov
-- systems and their uniqueness, and the transform of an external product
#print axioms AlgebraicGeometry.subsingleton_hom_shift_derivedBox_of_isProper
#print axioms AlgebraicGeometry.DiagonalResolution.hom_shift_transformedTerm_eq_zero
#print axioms AlgebraicGeometry.DiagonalResolution.exists_distTriang_boxPostnikov
#print axioms AlgebraicGeometry.DiagonalResolution.transformedPostnikov
#print axioms CategoryTheory.Triangulated.SequentialPostnikovSystem.exists_iso_map_fromZero
#print axioms AlgebraicGeometry.isIso_boxTransformHom
#print axioms AlgebraicGeometry.boxTransformHom_naturality_transform
#print axioms AlgebraicGeometry.functorBoxTransformIso_naturality_transform
#print axioms AlgebraicGeometry.functorBoxTransformIso_naturality_box
#print axioms AlgebraicGeometry.DiagonalResolution.exists_iso_transformedPostnikov
#print axioms AlgebraicGeometry.exists_forall_subsingleton_hom_tensorPowModule
#print axioms AlgebraicGeometry.DiagonalResolution.exists_stageAugmentation
#print axioms AlgebraicGeometry.exists_forall_isLE_pushforwardTensor_twistPerfect
#print axioms AlgebraicGeometry.exists_forall_kernelIntegralTransform_twistPerfect
#print axioms AlgebraicGeometry.exists_forall_distTriang_twistPerfect

-- The kernel of a fully faithful functor on high twists: [Bal09, 7.7 to 7.11]
#print axioms CategoryTheory.Triangulated.SequentialPostnikovSystem.hom_ext_map_fromZero
#print axioms AlgebraicGeometry.exists_forall_iso_twistPerfect
#print axioms AlgebraicGeometry.exists_forall_isZero_homology_transformedPostnikov
#print axioms AlgebraicGeometry.exists_forall_iso_truncGE
#print axioms AlgebraicGeometry.exists_kernel_forall_iso_twistPerfect
#print axioms AlgebraicGeometry.exists_kernel_forall_isPerfect_twistPerfect

-- A kernel that agrees with an equivalence on high twists: [Bal09, Lemma 7.12]
#print axioms CategoryTheory.ObjectProperty.localizingClosure_ofObj_eq_top
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_ofObj_of_isCompactObject
#print axioms CategoryTheory.Functor.full_and_faithful_of_localizingClosure
#print axioms CategoryTheory.Functor.isEquivalence_of_localizingClosure
#print axioms CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_of_tensorObj_iso_tensorUnit
#print axioms AlgebraicGeometry.localizingClosure_tensorPowQCoh
#print axioms AlgebraicGeometry.instPreservesColimitsOfShapeFourierMukaiQCoh
#print axioms AlgebraicGeometry.exists_forall_subsingleton_hom_tensorPowModule_shift
#print axioms AlgebraicGeometry.isEquivalence_fourierMukaiQCoh_of_twistPerfect

-- Equivalences of `D^b_coh` of projective schemes over a field: [Bal09, Theorem 7.13]
#print axioms DCAG.IntegralTransform.isEquivalenceOn_dqc_schemeAssociated
#print axioms DCAG.IntegralTransform.isEquivalenceOn_dqc_transformOver_schemeKernel_iff
#print axioms DCAG.IntegralTransform.isEquivalenceOn_boundedCoherentDerived_fourierMukai
#print axioms AlgebraicGeometry.isEquivalence_perfectRestriction
#print axioms AlgebraicGeometry.linear_perfectRestriction
#print axioms AlgebraicGeometry.exists_kernel_isEquivalenceOn_boundedCoherentDerived
#print axioms DCAG.CompleteIntersection.areFourierMukaiPartners_of_isEquivalence
