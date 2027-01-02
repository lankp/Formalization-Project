/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of duality, direct images and projective bundles over a field

The `#print axioms` lines of the declarations on modules, varieties, projective bundles, stalks and
duality that these kernels use; each must report only `propext`, `Classical.choice` and
`Quot.sound`. It needs the full build.
-/

-- The support of a direct image along an affine morphism
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_isOpenImmersion
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_subset_preimage_of_isAffineHom
-- Closed immersions and the functions which act as zero
#print axioms AlgebraicGeometry.IsClosedImmersion.isAnnihilatedByFunction_iff_app_eq_zero
#print axioms
    AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction.smul_homology_eq_zero_of_restrict
#print axioms AlgebraicGeometry.Scheme.Modules.derivedPushforwardIsoOfIsClosedImmersion
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPushforward_of_isClosedImmersion
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_locallyConstantShift
#print axioms AlgebraicGeometry.Scheme.Modules.germ_app_eq_zero_of_smul_eq_zero
#print axioms AlgebraicGeometry.Scheme.Modules.homologyDerivedPushforwardIsoOfIsClosedImmersion
#print axioms AlgebraicGeometry.Scheme.Modules.homologyLocallyConstantShiftIso
#print axioms AlgebraicGeometry.Scheme.Modules.isAnnihilatedByFunction_derivedPushforward
#print axioms AlgebraicGeometry.Scheme.Modules.smul_eq_zero_of_iso
#print axioms AlgebraicGeometry.Scheme.Modules.smul_restrict_eq
#print axioms AlgebraicGeometry.Scheme.Modules.supp_eq_univ_of_isInvertible
-- The structure sheaf of a closed subscheme as a complex
#print axioms DCAG.Duality.boundedCoherentDerived_derivedPushforward_derivedUnitObject
#print axioms DCAG.Duality.derivedSupp_derivedPushforward_derivedUnitObject
-- The support of a derived pullback
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_isPseudoCoherent
#print axioms AlgebraicGeometry.Scheme.Modules.fgHomology_derivedStalk
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_derivedPullback_Spec_iff
#print axioms AlgebraicGeometry.Scheme.Modules.mem_derivedSupp_iff_not_isZero_derivedStalk
#print axioms DerivedCategory.isZero_of_isZero_extendScalars_field
-- The derived pullback to the spectrum of a field
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_Spec_iso_unit_shift
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_stalk_iso
-- Descent of complexes supported on a section
#print axioms AlgebraicGeometry.Scheme.Modules.derivedPushforwardModulesSingleShiftIso
#print axioms AlgebraicGeometry.Scheme.Modules.exists_section_iso_derivedPushforward_of_isPullback
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_of_isZero_pullback
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_iso_single_of_derivedPullback
-- Splitting an object by a decomposition of its support
#print axioms AlgebraicGeometry.Scheme.Modules.exists_iso_biprod_of_derivedSupp_eq_union
#print axioms AlgebraicGeometry.Scheme.Modules.isConnected_derivedSupp
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_derivedRestrict_obj_iff
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_homology_schemeModulesComparison_iso
-- Derived tensor products at the residue field of a point
#print axioms AlgebraicGeometry.Scheme.Modules.isPseudoCoherent_derivedStalk
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedStalk_iso_shift_of_twist_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_residueField_twist_iso
#print axioms DerivedCategory.exists_isLE_and_finite_homology_of_isPseudoCoherent
#print axioms DerivedCategory.nonempty_derivedTensor_self_shift_iso
#print axioms DerivedCategory.nonempty_extendScalars_self_shift_iso
-- Sheaves on a finite disjoint union of open subschemes
#print axioms AlgebraicGeometry.Scheme.Modules.exists_forall_nonempty_restrict_iso
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_derivedPullback_derivedPushforward_of_disjoint
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_restrict_pushforward_of_disjoint_range
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_iso_of_forall_derivedPullback_iso
#print axioms AlgebraicGeometry.Scheme.exists_forall_comp_eq_of_disjoint
-- Modules whose support is finite over the base
#print axioms AlgebraicGeometry.Scheme.Modules.isFinite_annihilatorIdeal_subschemeι_comp
#print axioms AlgebraicGeometry.Scheme.Modules.exists_pushforward_annihilatorIdeal_cohomologySum_iso
#print axioms AlgebraicGeometry.Scheme.Modules.isCoherent_cohomologySum
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_homology_of_isZero_pushforward
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_cohomologySum_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_homology_derivedPushforward_iso_pushforward_homology
#print axioms AlgebraicGeometry.Scheme.Modules.supp_cohomologySum_subset
#print axioms AlgebraicGeometry.isFinite_of_finite_preimage_singleton_of_isClosed
-- Invertible modules as complexes with quasi-coherent cohomology
#print axioms DCAG.Duality.isInvertible_exteriorPower_two
#print axioms DCAG.Duality.isInvertible_tensorUnit
#print axioms DCAG.Duality.lineSingle
#print axioms DCAG.Duality.lineSingleIso
#print axioms DCAG.Duality.lineSingle_eq
#print axioms DCAG.Duality.nonempty_dual_lineSingle_tensor
#print axioms DCAG.Duality.nonempty_dual_tensor
#print axioms DCAG.Duality.nonempty_lineSingle_pullback
#print axioms DCAG.Duality.nonempty_lineSingle_tensor
#print axioms DCAG.Duality.nonempty_lineSingle_tensor_unit
-- Complexes which are invariant under an invertible twist
#print axioms AlgebraicGeometry.Scheme.Modules.fiberRank_genericPoint_ne_zero
#print axioms AlgebraicGeometry.Scheme.Modules.invertibleCurveDegree_eq_zero_of_tensor_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_single_iso_of_isInvertible
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_unit_shift_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedTensor_iso_of_shift
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedTensor_shift_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedTensor_unit_shift_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_homology_tensor_iso_of_derivedTensor_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_iso_pullback_of_derivedPullback_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensor_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_tensor_iso_congr
-- The shift of a sheaf by a locally constant function
#print axioms AlgebraicGeometry.Scheme.Modules.derivedPullbackSingleShiftIso
#print axioms AlgebraicGeometry.Scheme.Modules.disjoint_levelSet
#print axioms AlgebraicGeometry.Scheme.Modules.mem_levelSet
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedPullback_locallyConstantShift_iso
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq
#print axioms HomologicalComplex.nonempty_iso_single
-- The derived direct image of a module with at most one higher direct image
#print axioms DCAG.Duality.isZero_derivedPushforward_single
#print axioms DCAG.Duality.nonempty_derivedPushforward_pullback_iso
#print axioms DCAG.Duality.nonempty_derivedPushforward_single_iso
-- Derived tensor products of morphisms on schemes
#print axioms AlgebraicGeometry.derivedPullbackTensorIso_commSq
#print axioms AlgebraicGeometry.dtenAssocIso_commSq
#print axioms AlgebraicGeometry.dtenBraidIso_commSq
#print axioms AlgebraicGeometry.dtenMap_commSq_left
#print axioms AlgebraicGeometry.dtenMap_commSq_right
#print axioms AlgebraicGeometry.dtenMap_comp
#print axioms AlgebraicGeometry.dtenMap_comp_assoc
#print axioms AlgebraicGeometry.dtenMap_comp_map
#print axioms AlgebraicGeometry.dtenMap_comp_map_assoc
#print axioms AlgebraicGeometry.dtenMap_eq
#print axioms AlgebraicGeometry.dtenMap_id
#print axioms AlgebraicGeometry.dtenMap_id_left
#print axioms AlgebraicGeometry.dtenMap_id_right
#print axioms AlgebraicGeometry.map_comp_dtenMap
#print axioms AlgebraicGeometry.map_comp_dtenMap_assoc
#print axioms AlgebraicGeometry.projectionFormulaMap_commSq
-- Derived tensor products of morphisms on schemes
#print axioms AlgebraicGeometry.dtenMap
-- Complexes with one-dimensional fibres
#print axioms AlgebraicGeometry.Scheme.Modules.exists_locallyConstant_of_forall_isClosed
#print axioms AlgebraicGeometry.Scheme.Modules.exists_opens_restrict_iso_unit_and_disjoint_supp
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_derivedStalk_iso_single
#print axioms AlgebraicGeometry.Scheme.Modules.subset_supp_of_restrict_iso_unit
-- The derived equivalence between the projective bundles of two cokernels
#print axioms DCAG.Duality.isEquivalenceOn_pull_push_projectiveBundle_cokernel
#print axioms DCAG.Duality.isZero_of_pushforward_twist
-- Projective bundles of quotients of finite locally free modules, locally on the base
#print axioms DCAG.RelativeProj.exists_isImmersion_restrict
#print axioms DCAG.RelativeProj.twistingSheafNegOneTensorIso
-- The direct images of the twists on a projective bundle of rank two
#print axioms AlgebraicGeometry.exists_iso_nonempty_tautologicalTwist_iso_pullback_bundleTwist
#print axioms AlgebraicGeometry.isInvertible_tautologicalTwist
#print axioms AlgebraicGeometry.isQuasicoherent_tautologicalTwist
#print axioms AlgebraicGeometry.pullbackTensorIso
#print axioms AlgebraicGeometry.pullbackTensorUnitIso
#print axioms AlgebraicGeometry.tautologicalTwist
#print axioms AlgebraicGeometry.tautologicalTwistMulIso
#print axioms AlgebraicGeometry.tautologicalTwistZeroIso
#print axioms AlgebraicGeometry.tautologicalTwist_one
#print axioms DCAG.Duality.isZero_pushforward_tautologicalTwist_neg_one
#print axioms DCAG.Duality.nonempty_pushforward_tautologicalTwist_neg_two_iso
#print axioms DCAG.Duality.nonempty_pushforward_tautologicalTwist_zero_iso
-- Generation by two twists over a base
#print axioms DCAG.Duality.isZero_of_forall_restrictedTwistFamily_hom_eq_zero
#print axioms DCAG.Duality.isZero_of_isZero_pushforward_of_isImmersion
#print axioms DCAG.Duality.nonempty_iso_quasiCoherentDerivedPullback_obj_pushforward
-- A pull-push functor that is an equivalence
#print axioms CategoryTheory.Adjunction.rightOrthogonal_shiftClosure_ofObj_iff
#print axioms DCAG.Duality.full_and_faithful_quasiCoherentDerivedPullback
#print axioms DCAG.Duality.isEquivalence_comp_quasiCoherentDerivedPullback
-- A morphism whose pullback of coherent sheaves is the identity
#print axioms AlgebraicGeometry.Scheme.eq_id_of_natIso_pullback
#print axioms AlgebraicGeometry.Scheme.eq_zero_of_forall_germ_eq_zero
#print axioms AlgebraicGeometry.Scheme.exists_Γgerm_eq_pointTestModule
#print axioms AlgebraicGeometry.Scheme.forall_smul_Γgerm_eq_zero_congr_point
#print axioms AlgebraicGeometry.Scheme.fromSpecStalk_comp_eq_of_natIso
#print axioms AlgebraicGeometry.Scheme.isIso_of_forall_fromSpecStalk_factors
#print axioms AlgebraicGeometry.Scheme.stalkMap_germ_eq_of_natIso
#print axioms AlgebraicGeometry.Scheme.stalkMap_germ_sub_germ_mem_pow_of_natIso
-- Quasi-coherent modules as complexes with quasi-coherent cohomology
#print axioms DCAG.Duality.exists_distinguished_quasiCoherentSingle
#print axioms DCAG.Duality.nonempty_iso_pullback_quasiCoherentSingle
#print axioms DCAG.Duality.nonempty_iso_pushforward_quasiCoherentSingle
#print axioms DCAG.Duality.nonempty_iso_tensor_quasiCoherentSingle
#print axioms DCAG.Duality.nonempty_obj₃_iso_of_isZero
#print axioms DCAG.Duality.quasiCoherentSingleIso
#print axioms DCAG.Duality.quasiCoherentSingleMap
-- Functions which act as zero on a complex
#print axioms AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction
#print axioms AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction.derivedSheafHom
#print axioms AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction.of_iso
#print axioms AlgebraicGeometry.Scheme.Modules.IsAnnihilatedByFunction.smul_homology_eq_zero
#print axioms AlgebraicGeometry.Scheme.Modules.functionToEnd
#print axioms AlgebraicGeometry.Scheme.Modules.functionToEnd_app_apply
#print axioms AlgebraicGeometry.Scheme.Modules.isAnnihilatedByFunction_Q_obj
#print axioms AlgebraicGeometry.Scheme.Modules.linearCatCenter
-- Specialization of the cohomology of derived stalks
#print axioms AlgebraicGeometry.Scheme.Modules.stalkSpecialization
#print axioms AlgebraicGeometry.Scheme.Modules.stalkSpecialization_map
#print axioms AlgebraicGeometry.Scheme.derivedStalkSpecialization
#print axioms AlgebraicGeometry.Scheme.derivedStalkSpecialization_map
#print axioms AlgebraicGeometry.Scheme.derivedStalkSpecialization_singleStalkClass
#print axioms AlgebraicGeometry.Scheme.singleStalkClass
#print axioms AlgebraicGeometry.Scheme.singleStalkClass_map
-- Lattices of generic cohomology under isomorphisms of derived tensor products
#print axioms Dualizing.image_range_extendClass_eq
-- Derived extension of scalars of a module in degree zero
#print axioms RingTheory.TorProducts.extensionToSingle
#print axioms RingTheory.TorProducts.homEquiv_extensionToSingle
#print axioms RingTheory.TorProducts.map_extensionToSingle_extendClass
#print axioms RingTheory.TorProducts.map_mapDerivedCategorySingleFunctor_inv_singleClass
#print axioms RingTheory.TorProducts.map_singleClass
#print axioms RingTheory.TorProducts.singleClass
#print axioms RingTheory.TorProducts.unit_comp_singleMapHomologicalComplex
-- Derived base change of the stalks of a derived pullback
#print axioms AlgebraicGeometry.Scheme.Hom.exists_linearMap_extendClass_pullbackStalkClass
#print axioms AlgebraicGeometry.Scheme.Hom.isLE_derivedStalk_pullback
#print axioms AlgebraicGeometry.Scheme.Hom.isZero_homology_extendScalars_pullback
#print axioms AlgebraicGeometry.Scheme.Hom.span_range_extendClass_pullbackStalkClass
-- Stalks at a generalization as derived localizations
#print axioms AlgebraicGeometry.Scheme.derivedStalkExtension
#print axioms AlgebraicGeometry.Scheme.derivedStalkSpecializationNatTrans
#print axioms AlgebraicGeometry.Scheme.homologyMap_derivedStalkExtension_extendClass
#print axioms AlgebraicGeometry.Scheme.homologyMap_derivedStalkSpecializationNatTrans
#print axioms AlgebraicGeometry.Scheme.isIso_derivedStalkExtension_app
#print axioms AlgebraicGeometry.Scheme.stalkSpecializationNatTrans
-- Derived base change of the stalks at a generalization
#print axioms AlgebraicGeometry.Scheme.derivedStalkBaseChange
#print axioms AlgebraicGeometry.Scheme.homologyMap_derivedStalkBaseChange_extendClass
#print axioms AlgebraicGeometry.Scheme.isIso_derivedStalkBaseChange_app
-- Derived base change of the stalks of a derived tensor product at a generalization
#print axioms AlgebraicGeometry.Scheme.derivedStalkTensorBaseChange
#print axioms AlgebraicGeometry.Scheme.derivedStalkTensorExtensionIso
#print axioms AlgebraicGeometry.Scheme.derivedStalkTensorExtensionMapIso
#print axioms AlgebraicGeometry.Scheme.derivedStalkTensorExtensionMapIso_comp_baseChange
#print axioms AlgebraicGeometry.Scheme.exists_homologyMap_derivedStalkTensorBaseChange_product
#print axioms AlgebraicGeometry.Scheme.isIso_derivedStalkTensorBaseChange
-- Naturality of the comparison between the cohomology of an exact functor and its value
#print axioms CategoryTheory.Functor.homologyMap_mapDerivedCategoryCompIso_hom_app
#print axioms CategoryTheory.NatTrans.homologyMap_mapDerivedCategory_app
-- Classes in a composite of derived extensions of scalars
#print axioms RingTheory.TorProducts.derivedExtensionScalarsCompIso
#print axioms RingTheory.TorProducts.homologyMap_derivedExtensionScalarsCompIso_extendClass
-- Cohomology of a derived localization
#print axioms RingTheory.TorProducts.exists_smul_eq_extendClass
#print axioms RingTheory.TorProducts.exists_smul_eq_zero_of_extendClass_eq_zero
#print axioms RingTheory.TorProducts.isZero_homology_derivedExtensionScalars_of_flat
-- Finiteness of the derived extension of scalars of a stalk
#print axioms AlgebraicGeometry.Scheme.finite_homology_derivedExtensionScalars_derivedStalk
#print axioms AlgebraicGeometry.Scheme.finite_homology_derivedStalk
-- Stalks of a complex supported on an immersion
#print axioms AlgebraicGeometry.nonempty_derivedStalk_iso_restrictScalars
#print axioms AlgebraicGeometry.nonempty_derivedStalk_iso_single_shift
-- Products and derived extension of scalars
#print axioms RingTheory.TorProducts.derivedTensorBaseChangeIso_hom_naturality
#print axioms RingTheory.TorProducts.exists_linearMap_extendClass_eq
#print axioms RingTheory.TorProducts.exists_map_product_extendClass_eq_smul
#print axioms RingTheory.TorProducts.span_range_extendClass_eq_top
-- Products with flat modules on the cohomology of a derived tensor product
#print axioms RingTheory.TorProducts.cohomologyTensorProduct_naturality_right
#print axioms RingTheory.TorProducts.exists_hom_single_apply_eq
#print axioms RingTheory.TorProducts.isZero_homology_derivedTensor_single_of_flat
#print axioms RingTheory.TorProducts.surjective_cohomologyTensorProduct_single_of_flat
-- Products with a free generator of the cohomology
#print axioms RingTheory.TorProducts.IsFreeGenerator
#print axioms RingTheory.TorProducts.IsFreeGenerator.extendClass
#print axioms RingTheory.TorProducts.IsFreeGenerator.map_iso
#print axioms RingTheory.TorProducts.bijective_product_of_isFreeGenerator
#print axioms RingTheory.TorProducts.exists_hom_map_unitClass_eq
#print axioms RingTheory.TorProducts.exists_smul_unitClass_eq
#print axioms RingTheory.TorProducts.extendClass_naturality
#print axioms RingTheory.TorProducts.hom_ext_unitClass
#print axioms RingTheory.TorProducts.isFreeGenerator_single
#print axioms RingTheory.TorProducts.map_extendClass
#print axioms RingTheory.TorProducts.map_product
#print axioms RingTheory.TorProducts.product_apply
#print axioms RingTheory.TorProducts.unitClass
-- Products with a free generator of the cohomology
#print axioms RingTheory.TorProducts.extendClass
#print axioms RingTheory.TorProducts.product
-- Specialization of the class of an element in a derived pullback
#print axioms AlgebraicGeometry.Scheme.Hom.derivedPullbackSingleStalkIso_hom_comp
#print axioms AlgebraicGeometry.Scheme.Hom.derivedPullbackToSingle
#print axioms AlgebraicGeometry.Scheme.Hom.derivedStalkSpecialization_pullbackStalkClass
#print axioms AlgebraicGeometry.Scheme.Hom.isIso_derivedPullbackToSingle_of_isFlat
#print axioms AlgebraicGeometry.Scheme.Hom.map_derivedPullbackToSingle_pullbackStalkClass
#print axioms AlgebraicGeometry.Scheme.Hom.map_pullbackStalkClass
#print axioms AlgebraicGeometry.Scheme.Hom.pullbackStalk
#print axioms AlgebraicGeometry.Scheme.Hom.stalkSpecialization_pullbackStalk
#print axioms AlgebraicGeometry.Scheme.singleStalkClass_zero
-- Lattices in the stalks of modules at a generalization
#print axioms AlgebraicGeometry.Scheme.span_range_stalkSpecialization_eq
-- Products on the stalks of a derived tensor product with a pullback
#print axioms AlgebraicGeometry.Scheme.Hom.bijective_tensorStalkProduct
#print axioms AlgebraicGeometry.Scheme.Hom.existsUnique_addEquiv_stalkProduct
#print axioms AlgebraicGeometry.Scheme.Hom.isFreeGenerator_pullbackStalkClass
#print axioms AlgebraicGeometry.Scheme.Hom.isZero_homology_stalk_derivedTensor
#print axioms AlgebraicGeometry.Scheme.Hom.tensorStalkProduct_tmul
-- Products on the stalks of a derived tensor product with a pullback
#print axioms AlgebraicGeometry.Scheme.Hom.derivedPullbackSingleStalkIso
#print axioms AlgebraicGeometry.Scheme.Hom.pullbackStalkClass
#print axioms AlgebraicGeometry.Scheme.Hom.stalkProduct
#print axioms AlgebraicGeometry.Scheme.Hom.tensorStalkProduct
-- Products of classes in derived stalks and specialization
#print axioms AlgebraicGeometry.Scheme.derivedStalkProduct
#print axioms AlgebraicGeometry.Scheme.derivedStalkProduct_map
#print axioms AlgebraicGeometry.Scheme.exists_derivedStalkSpecialization_product_eq
-- Specialization of derived stalks is a localization
#print axioms AlgebraicGeometry.Scheme.Modules.exists_smul_eq_zero_of_stalkSpecialization_eq_zero
#print axioms AlgebraicGeometry.Scheme.Modules.exists_stalkSpecialization_eq_smul
#print axioms AlgebraicGeometry.Scheme.exists_derivedStalkSpecialization_eq_smul
#print axioms AlgebraicGeometry.Scheme.exists_smul_eq_zero_of_derivedStalkSpecialization_eq_zero
-- Naturality of the stalks of derived tensor products
#print axioms AlgebraicGeometry.derivedStalkTensorIso_hom_naturality
-- Reflexive modules on a normal scheme
#print axioms AlgebraicGeometry.Scheme.bijective_presheaf_map_inf_of_isNormal
#print axioms DCAG.AlgebraicGeometry.ReflexiveModules.bijective_dualSheaf_presheaf_map_inf
#print axioms DCAG.AlgebraicGeometry.ReflexiveModules.isIso_restrictAdjunction_unit_dualSheaf
#print axioms DCAG.AlgebraicGeometry.ReflexiveModules.isIso_restrictAdjunction_unit_of_isReflexive
#print axioms IsDiscreteValuationRing.free_of_depth_ne_zero
#print axioms DCAG.AlgebraicGeometry.ReflexiveModules.isCoherent_dualSheaf
#print axioms DCAG.AlgebraicGeometry.ReflexiveModules.isReflexive_of_sheafHasPropertySk_two
-- The dualizing module of a normal scheme is reflexive
#print axioms DCAG.Duality.isReflexive_relativeDualizingModule
#print axioms DCAG.Duality.supp_relativeDualizingModule_eq_univ
-- Duality for a finite morphism on the lowest cohomology sheaf
#print axioms AlgebraicGeometry.Scheme.Hom.nonempty_pushforward_homology_iso_homSheaf
#print axioms AlgebraicGeometry.Scheme.Hom.isGE_obj_of_isFinite
-- The dualizing sheaf along a component and differential forms on the normalization
#print axioms DCAG.FieldKernels.exists_dualizingSheaf_hom_genericStalkImage
#print axioms DCAG.FieldKernels.exists_stalk_dualizingSheaf_equiv_forms
#print axioms DCAG.FieldKernels.exists_stalk_dualizingSheaf_equiv_forms_normalization
#print axioms DCAG.FieldKernels.isDiscreteValuationRing_of_stalkImage_subset
#print axioms DCAG.FieldKernels.isDualizingComplex_stalk_dualizingSheaf
#print axioms DCAG.FieldKernels.isQuasicoherent_dualizingSheaf
#print axioms DCAG.FieldKernels.range_evalOne_le_stalkImage
#print axioms DCAG.FieldKernels.ringKrullDim_stalk_eq_one_iff_of_isFinite
-- The dualizing complex of a scheme over a field
#print axioms DCAG.FieldKernels.disjoint_supp_homology_dualizingComplex
#print axioms DCAG.FieldKernels.exists_isInvertible_derivedPullback_dualizingSheaf_iso
#print axioms DCAG.FieldKernels.finrank_stalk_dualizingSheaf_eq_one
#print axioms DCAG.FieldKernels.homologyDerivedStalkIso
#print axioms DCAG.FieldKernels.isClosed_singleton_of_isClosed_fieldGorensteinLocus
#print axioms DCAG.FieldKernels.isGorensteinLocalRing_stalk_iff_exists_iso_shift
#print axioms DCAG.FieldKernels.isInvertible_pullback_dualizingSheaf
#print axioms DCAG.FieldKernels.isNormalizedDualizingComplex_derivedStalk_dualizingComplex
#print axioms DCAG.FieldKernels.isNormalizedDualizingComplex_stalk_dualizingSheaf_shift
#print axioms DCAG.FieldKernels.mem_fieldGorensteinLocus
#print axioms DCAG.FieldKernels.nonempty_derivedPullback_dualizingComplex_iso
#print axioms DCAG.FieldKernels.nonempty_derivedPullback_single_iso
#print axioms DCAG.FieldKernels.nonempty_derivedStalk_iso_single
#print axioms DCAG.FieldKernels.nonempty_dualizingComplex_iso_dualizingSheaf_shift
#print axioms DCAG.FieldKernels.ringKrullDim_stalk_eq_natDim
#print axioms DCAG.FieldKernels.ringKrullDim_stalk_eq_of_iso_shift
#print axioms Dualizing.IsNormalizedDualizingComplex.not_isZero
#print axioms Dualizing.eq_localRingDimension_of_isNormalizedDualizingComplex
#print axioms Dualizing.isNormalizedDualizingComplex_zero_iff
#print axioms Dualizing.ringKrullDim_eq_localRingDimension
-- The complex $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is dualizing
#print axioms DCAG.FieldKernels.isDualizingComplex_dualizingComplex
-- The dualizing complex and the dualizing sheaf of a scheme over a field
#print axioms DCAG.FieldKernels.dualizingComplex
#print axioms DCAG.FieldKernels.dualizingSheaf
-- The Gorenstein locus of a scheme over a field
#print axioms DCAG.FieldKernels.fieldGorensteinLocus
-- The dualizing sheaf of a normal variety as a sheaf of forms
#print axioms DCAG.FieldKernels.dualizingSheafIsoCanonicalForms
#print axioms DCAG.FieldKernels.exists_dualizingSheaf_hom_genericSheaf
#print axioms DCAG.FieldKernels.genericSection_mem_pushforwardCanonicalForms_iff_mem_range
#print axioms DCAG.FieldKernels.injective_stalkSpecializes_dualizingSheaf
#print axioms DCAG.FieldKernels.nonempty_dualizingSheaf_iso_canonicalForms
#print axioms DCAG.FieldKernels.nonempty_pullback_relativeDualizingModule_iso
#print axioms DCAG.FieldKernels.pushforwardDualizingSheafIso
#print axioms DCAG.FieldKernels.topologicalKrullDim_eq_of_isProper_of_isBirational
-- The dualizing sheaf of a proper scheme over a field
#print axioms DCAG.FieldKernels.nonempty_dualizingSheaf_iso_relativeDualizingModule
-- The stalks of the dualizing sheaf of a normal proper variety
#print axioms DCAG.FieldKernels.exists_stalk_dualizingSheaf_addEquiv_forms
-- The trace on dualizing sheaves for a finite morphism
#print axioms DCAG.FieldKernels.dualizingComplexQc
#print axioms DCAG.FieldKernels.dualizingComplexQcIso
#print axioms DCAG.FieldKernels.nonempty_pushforward_dualizingSheaf_iso_homSheaf
#print axioms DCAG.FieldKernels.isGE_dualizingComplexQc
#print axioms DCAG.FieldKernels.nonempty_dualizingComplexQc_comp_iso
#print axioms DCAG.FieldKernels.schemeModulesComparisonInverseIso
-- The relative dualizing complex on a smooth open subset
#print axioms DCAG.Duality.conormalSheafGraphIso
#print axioms DCAG.Duality.derivedPullbackGraphSectionIso
#print axioms DCAG.Duality.derivedPullbackRelativeDualizingComplexIso
#print axioms DCAG.Duality.exteriorPowerNormalTensorConormalIso
#print axioms DCAG.Duality.isFiniteLocallyFreeOfRank_conormalSheaf_graphSection
#print axioms DCAG.Duality.isImmersion_graphSection
#print axioms DCAG.Duality.isoSingleFunctorExteriorPowerConormalOfDerivedTensorIso
#print axioms DCAG.Duality.twistedInverseImageGraphIso
-- Traces of affine morphisms
#print axioms AlgebraicGeometry.Scheme.Hom.IsTrace
#print axioms AlgebraicGeometry.Scheme.Hom.evalOneOfIso
#print axioms AlgebraicGeometry.Scheme.Hom.isTrace_evalOneOfIso
#print axioms AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_top
-- The stalk of a trace at the generic point
#print axioms AlgebraicGeometry.Scheme.IsGenericStalk
#print axioms AlgebraicGeometry.Scheme.exists_bijective_isGenericStalk
#print axioms AlgebraicGeometry.Scheme.exists_germToFunctionField_ne_zero
#print axioms AlgebraicGeometry.Scheme.exists_mem_pushforwardStalkImage_of_mem_genericStalkImage
#print axioms AlgebraicGeometry.Scheme.inv_stalkMap_germToFunctionField
#print axioms AlgebraicGeometry.Scheme.isLocalization_atPrime_functionField
#print axioms AlgebraicGeometry.Scheme.isScalarTower_stalkFunctionField
#print axioms AlgebraicGeometry.Scheme.mem_pushforwardStalkImage_of_forall_mem_genericStalkImage
#print axioms AlgebraicGeometry.Scheme.mem_range_evalOne_iff_mem_pushforwardStalkImage
#print axioms AlgebraicGeometry.Scheme.pushforwardStalkImage
#print axioms AlgebraicGeometry.Scheme.pushforwardStalkImage_subset
#print axioms AlgebraicGeometry.Scheme.stalkFunctionFieldAlgebra
#print axioms AlgebraicGeometry.Scheme.stalkFunctionFieldModule
-- Biduality and relative duals
#print axioms AlgebraicGeometry.Scheme.Hom.derivedCategoryBMinus_tensor_derivedPullback
#print axioms AlgebraicGeometry.Scheme.Hom.nonempty_tensor_derivedPullback_iso_of_relativeDual_iso
#print axioms AlgebraicGeometry.Scheme.boundedCoherentDerived_of_isDualizingComplex
#print axioms AlgebraicGeometry.Scheme.derivedCategoryBMinus_isCoherent_tensor
-- The twisted inverse image of a dualizing complex
#print axioms AlgebraicGeometry.Scheme.Hom.dualTensorPullbackIso
#print axioms AlgebraicGeometry.Scheme.Hom.twistedDualizingComplex
#print axioms AlgebraicGeometry.Scheme.Hom.twistedInverseImageMapIso
#print axioms AlgebraicGeometry.Scheme.Hom.twistedInverseImageQcObjIso
#print axioms AlgebraicGeometry.Scheme.Hom.twistedStructureSheafIsoDual
#print axioms AlgebraicGeometry.Scheme.derivedQuasiCoherent_of_isDualizingComplex
#print axioms AlgebraicGeometry.Scheme.plusCoh_structureSheafQc
-- The twisted inverse image of the structure sheaf
#print axioms AlgebraicGeometry.Scheme.Hom.derivedPushforwardQc
#print axioms AlgebraicGeometry.Scheme.Hom.derivedQuasiCoherent_relativeDual
#print axioms AlgebraicGeometry.Scheme.Hom.isBoundedBelow_twistedInverseImageQc_obj
#print axioms AlgebraicGeometry.Scheme.Hom.relativeDualRepresentableBy
#print axioms AlgebraicGeometry.Scheme.Hom.tensorPushforwardQc
#print axioms AlgebraicGeometry.Scheme.Hom.twistedInverseImageQcAdj
#print axioms AlgebraicGeometry.Scheme.isZero_homology_quasiCoherentModelEquiv_iff
#print axioms AlgebraicGeometry.Scheme.tensorRightQc
#print axioms DerivedCategoryB.isBoundedBelow_singleFunctor_zero_obj
-- The twisted inverse image of the structure sheaf
#print axioms AlgebraicGeometry.Scheme.Hom.relativeDual
#print axioms AlgebraicGeometry.Scheme.Hom.twistedInverseImageQc
#print axioms AlgebraicGeometry.Scheme.Hom.twistedStructureSheaf
#print axioms AlgebraicGeometry.Scheme.quasiCoherentModelEquiv
#print axioms AlgebraicGeometry.Scheme.structureSheafQc
-- A criterion for a one-dimensional Cohen–Macaulay local ring to be a discrete valuation ring
#print axioms Dualizing.injective_evalOne_and_range_le
#print axioms Dualizing.injective_evalOne_integralClosure
#print axioms Dualizing.isDiscreteValuationRing_of_range_evalOne_eq
-- Modules that are dualizing complexes up to a shift
#print axioms Dualizing.IsDualizingComplex.bijective_algebraMap_moduleEnd
#print axioms Dualizing.IsDualizingComplex.finite_of_single
#print axioms Dualizing.IsDualizingComplex.isMaximalCohenMacaulay_of_single
-- The unit of a monoidal adjunction at the tensor unit
#print axioms CategoryTheory.Adjunction.isIso_unit_app_tensorUnit_of_iso
#print axioms CategoryTheory.MonObj.isIso_one_of_iso
-- Pairs of inverse objects of a symmetric monoidal category
#print axioms CategoryTheory.MonoidalCategory.exists_exactPairing_isIso
#print axioms CategoryTheory.MonoidalCategory.nonempty_iso_of_tensor_iso
#print axioms CategoryTheory.MonoidalCategory.tensorCancelIso
#print axioms CategoryTheory.MonoidalCategory.tensorCancelIso₂
#print axioms CategoryTheory.MonoidalCategory.tensorCancelIso₃
-- Products of sections under a monoidal functor
#print axioms CategoryTheory.Functor.exists_iso_obj_tensorObj
-- Full faithfulness of a pull-push functor and the projection formula
#print axioms CategoryTheory.Adjunction.bijective_comp_map
#print axioms CategoryTheory.Adjunction.bijective_comp_map_of_iso
#print axioms CategoryTheory.Adjunction.bijective_comp_map_tensor
#print axioms CategoryTheory.Adjunction.bijective_comp_map_tensor_right
#print axioms CategoryTheory.Adjunction.isIso_map_transpose
#print axioms CategoryTheory.Adjunction.isIso_unit_app_of_tensorUnit
#print axioms CategoryTheory.Adjunction.nonempty_iso_obj_of_iso
#print axioms CategoryTheory.Adjunction.nonempty_iso_obj_tensor
#print axioms CategoryTheory.Adjunction.transpose
-- Cohen-Macaulay local rings and the vanishing of Ext
#print axioms Module.IsMaximalCohenMacaulay.of_le_depth_quotient
#print axioms ModuleCat.exists_isRegular_of_le_depth
-- Depth of modules, and endomorphisms with a power in the ring
#print axioms ModuleCat.depth_le_of_retraction
#print axioms ModuleCat.le_depth_iff
#print axioms ModuleCat.le_depth_of_exact
#print axioms ModuleCat.le_depth_of_pow_eq_smul
#print axioms ModuleCat.le_depth_pi
-- The transcendence degree of the ring of a monoid in a rational vector space
#print axioms AddMonoidAlgebra.isDomain_addSubmonoid
#print axioms AddMonoidAlgebra.trdeg_addSubmonoid_le
#print axioms Submodule.exists_nsmul_add_eq_of_mem_span
-- The ideal of the vertex of a monoid algebra
#print axioms AddMonoidAlgebra.isMaximal_of_forall_single_mem
-- Cohen-Macaulay rings as Cohen-Macaulay modules
#print axioms Module.IsCohenMacaulay.isMaximalCohenMacaulay_of_disjoint
#print axioms Module.IsCohenMacaulay.mvPolynomial
#print axioms Module.IsCohenMacaulay.of_isLocalization
#print axioms Module.IsCohenMacaulay.of_ringEquiv
#print axioms Module.IsMaximalCohenMacaulay.of_comap_ringEquiv
#print axioms isCohenMacaulayRing_iff_isCohenMacaulay
-- Homomorphisms from the integral closure, evaluated at `1`
#print axioms integralClosure.apply_eq_smul_apply_one
#print axioms integralClosure.evalOne_apply
#print axioms integralClosure.injective_evalOne
#print axioms integralClosure.isDiscreteValuationRing_of_range_evalOne_eq
#print axioms integralClosure.range_evalOne_le
#print axioms integralClosure.smul_mem_range_evalOne
-- Localization of a trace, and evaluation at `1`
#print axioms integralClosure.bijective_of_trace
#print axioms integralClosure.isLocalizedModule_of_exists_smul_eq
#print axioms integralClosure.mem_range_evalOne_iff_of_trace
#print axioms integralClosure.mem_range_evalOne_of_forall_exists
-- Differential forms of a subring of a field
#print axioms KaehlerDifferential.finrank_eq_trdeg
#print axioms KaehlerDifferential.finrank_exteriorPower_trdeg_eq_one
#print axioms KaehlerDifferential.injective_mapExteriorPower
#print axioms KaehlerDifferential.integralForms_congr
#print axioms KaehlerDifferential.integralForms_eq_span
#print axioms KaehlerDifferential.integralForms_mono
#print axioms KaehlerDifferential.mem_integralForms_iff_exists_smul_mem
#print axioms KaehlerDifferential.surjective_mapExteriorPower
-- Differential forms of a subring of a field
#print axioms KaehlerDifferential.integralForms
-- Forms that are regular in height one
#print axioms KaehlerDifferential.IsRegularInHeightOne
#print axioms KaehlerDifferential.IsRegularInHeightOne.exists_pow_smul
#print axioms KaehlerDifferential.IsRegularInHeightOne.exists_smul_mem_of_notMem
#print axioms KaehlerDifferential.IsRegularInHeightOne.of_isLocalization
#print axioms KaehlerDifferential.IsRegularInHeightOne.of_ringEquiv
#print axioms KaehlerDifferential.exists_smul_mem_integralForms
-- Variables in the minimal primes of an ideal with few generators
#print axioms MvPolynomial.exists_X_notMem_of_mem_minimalPrimes
-- Morphisms induced by the extreme cohomology objects
#print axioms DerivedCategory.exists_hom_shift_ne_zero_of_homology
#print axioms DerivedCategory.nonempty_iso_singleFunctor_obj_of_isField_end
-- Pseudo-coherent complexes over a local ring with one-dimensional fibre
#print axioms DerivedCategory.finrank_homology_extendScalars_field
#print axioms DerivedCategory.nonempty_iso_single_of_extendScalars_field
-- The Künneth formula over a field and cancellation in the derived category
#print axioms DerivedCategory.coeff_poincareSeries
#print axioms DerivedCategory.finrank_homology_derivedTensor
#print axioms DerivedCategory.finrank_homology_of_derivedTensor_iso_shift
#print axioms DerivedCategory.nonempty_iso_single_of_derivedTensor_iso_shift
#print axioms DerivedCategory.poincareSeries
#print axioms DerivedCategory.poincareSeries_derivedTensor
#print axioms DirectSum.finrank_eq_sum_of_subsingleton
-- Adjunctions of derived categories and the lowest cohomology object
#print axioms DerivedCategory.bijective_homologyFunctor_map_of_isGE
#print axioms DerivedCategory.bijective_map_comp_lowestCohomologyCounit
#print axioms DerivedCategory.isGE_obj_of_adjunction
#print axioms DerivedCategory.lowestCohomologyCounit
#print axioms DerivedCategory.nonempty_homologyFunctor_obj_iso_of_adjunction
-- Normality of complete intersections
#print axioms IsLocalCompleteIntersection.isNormalRing
#print axioms IsLocalCompleteIntersection.isNormalRing_of_forall_ne
-- Elements of the stalks of a sheaf of modules and extensions by zero
#print axioms ExtensionByZeroModules.exists_hom_jShriek_unit_stalk_eq
-- Affine charts of the projective bundle of a cokernel on the projective space
#print axioms AlgebraicGeometry.existsUnique_hom_Spec
#print axioms DCAG.RelativeProj.IsUniversalSolution
#print axioms DCAG.RelativeProj.IsUniversalSolution.l_eq
#print axioms DCAG.RelativeProj.IsUniversalSolution.of_quotient
#print axioms DCAG.RelativeProj.IsUniversalSolution.rel
#print axioms DCAG.RelativeProj.IsUniversalSolution.univ
#print axioms DCAG.RelativeProj.IsUniversalSolution.x_eq
#print axioms DCAG.RelativeProj.comp_specMap_eq_iff
#print axioms DCAG.RelativeProj.exists_spec_isOpenImmersion_bundleChart
-- Points of the projective bundle of a cokernel on the projective space
#print axioms DCAG.RelativeProj.IsNormalizedSolution
#print axioms DCAG.RelativeProj.exists_isNormalizedSolution
#print axioms DCAG.RelativeProj.exists_mem_bundleChart
#print axioms DCAG.RelativeProj.pointCoordinate
#print axioms DCAG.RelativeProj.pointCoordinate_self
#print axioms DCAG.RelativeProj.range_subset_coordinateOpen_of_pointCoordinate_ne_zero
-- Charts of the projective bundle of a cokernel
#print axioms DCAG.RelativeProj.UnitSplitting.Kills
#print axioms DCAG.RelativeProj.UnitSplitting.exists_isOpenImmersion_of_universal
#print axioms DCAG.RelativeProj.UnitSplitting.kills_iff
#print axioms DCAG.RelativeProj.UnitSplitting.kills_splitCoordVector
#print axioms DCAG.RelativeProj.map_comp_overQuotientMap_eq_zero_iff
-- The projective bundle of a cokernel where the matrix has an invertible entry
#print axioms DCAG.RelativeProj.HasCoordinateMatrix.coordinateOpen_le_fittingGeneratorOpen
#print axioms DCAG.RelativeProj.HasCoordinateMatrix.exists_isOpenImmersion_of_det
#print axioms DCAG.RelativeProj.HasCoordinateMatrix.ideal_comap_fittingIdeal
#print axioms DCAG.RelativeProj.range_subset_fittingGeneratorOpen
-- The projective bundle of a cokernel as a scheme of zeros
#print axioms DCAG.RelativeProj.exists_comp_projectiveBundleMapOfEpi_of_isColimit
-- Morphisms of modules on the projective space given by a matrix
#print axioms DCAG.RelativeProj.HasCoordinateMatrix
#print axioms DCAG.RelativeProj.HasCoordinateMatrix.dual
#print axioms DCAG.RelativeProj.HasCoordinateMatrix.pullback_map_ne_zero
#print axioms DCAG.RelativeProj.HasCoordinateMatrix.pullback_map_ne_zero_of_mem
#print axioms DCAG.RelativeProj.evalMatrix
#print axioms DCAG.RelativeProj.evalMatrix_transpose
#print axioms DCAG.RelativeProj.map_evalMatrix
-- The projective bundle of the cokernel of a matrix on the projective space
#print axioms DCAG.RelativeProj.appTop_coordinateMatrix
#print axioms DCAG.RelativeProj.bundleChart
#print axioms DCAG.RelativeProj.bundleOverCoordinateOpen
#print axioms DCAG.RelativeProj.comp_eq_iff_affineCoordinate_eq
#print axioms DCAG.RelativeProj.coordinateBasisSource
#print axioms DCAG.RelativeProj.coordinateBasisSource_comp
#print axioms DCAG.RelativeProj.coordinateBasisTarget
#print axioms DCAG.RelativeProj.coordinateMatrix
#print axioms DCAG.RelativeProj.coordinateMatrix_comp_coordinateQuotientMap
#print axioms DCAG.RelativeProj.coordinateQuotientMap
#print axioms DCAG.RelativeProj.epi_coordinateQuotientMap
#print axioms DCAG.RelativeProj.exists_isOpenImmersion_bundleChart
#print axioms DCAG.RelativeProj.exists_solution_of_range_subset
#print axioms DCAG.RelativeProj.isColimitCoordinateQuotientMap
#print axioms DCAG.RelativeProj.isOpenImmersion_bundleOverCoordinateOpen
#print axioms DCAG.RelativeProj.isPullback_bundleOverCoordinateOpen
#print axioms DCAG.RelativeProj.range_comp_coordinateOpen_ι
#print axioms DCAG.RelativeProj.range_coordinateOpen_ι
#print axioms DCAG.RelativeProj.restrictToCoordinateOpen
-- The affine charts of the projective space
#print axioms DCAG.RelativeProj.IsUniversalPoint
#print axioms DCAG.RelativeProj.IsUniversalPoint.univ
#print axioms DCAG.RelativeProj.IsUniversalPoint.x_eq
#print axioms DCAG.RelativeProj.exists_isOpenImmersion_range_eq_coordinateOpen
#print axioms DCAG.RelativeProj.mem_coordinateOpen_of_notMem
-- The projective bundle of a module where it is generated by one section
#print axioms AlgebraicGeometry.exists_isOpenImmersion_of_isPullback
#print axioms AlgebraicGeometry.fittingIdeal_le_of_epi
#print axioms AlgebraicGeometry.isFiniteLocallyFreeOfRank_one_of_epi
#print axioms DCAG.RelativeProj.eq_of_comp_projectiveBundleToBase_eq
#print axioms DCAG.RelativeProj.exists_isOpenImmersion_of_range_subset
#print axioms DCAG.RelativeProj.exists_iso_fittingRankStratum
#print axioms DCAG.RelativeProj.exists_iso_preimage_fittingGeneratorOpen
#print axioms DCAG.RelativeProj.isFiniteLocallyFreeOfRank_one_pullback
-- Homogeneous coordinates on the projective space over a scheme
#print axioms DCAG.RelativeProj.Scheme.freeSheafCofan
#print axioms DCAG.RelativeProj.Scheme.freeSheafInj
#print axioms DCAG.RelativeProj.Scheme.freeSheafOmit
#print axioms DCAG.RelativeProj.Scheme.freeSheafOmitBasis
#print axioms DCAG.RelativeProj.UnitSplitting.ofFreeSheaf
#print axioms DCAG.RelativeProj.affineCoordinate
#print axioms DCAG.RelativeProj.affineCoordinate_comp
#print axioms DCAG.RelativeProj.affineCoordinate_mul_affineCoordinate
#print axioms DCAG.RelativeProj.affineCoordinate_self
#print axioms DCAG.RelativeProj.basisMap_freeSheafOmitBasis
#print axioms DCAG.RelativeProj.coordinateOpen
#print axioms DCAG.RelativeProj.coordinateSection
#print axioms DCAG.RelativeProj.coordinateTrivialization
#print axioms DCAG.RelativeProj.epi_freeSheafOmit
#print axioms DCAG.RelativeProj.eq_of_affineCoordinate_eq
#print axioms DCAG.RelativeProj.exists_affineCoordinate_eq
#print axioms DCAG.RelativeProj.exists_mem_coordinateOpen
#print axioms DCAG.RelativeProj.isQuasicoherent_freeSheaf
#print axioms DCAG.RelativeProj.pullbackUnitIso_inv_comp_map_hyperplaneSectionHom
#print axioms DCAG.RelativeProj.pullback_map_coordinateSection
#print axioms DCAG.RelativeProj.range_subset_coordinateOpen_of_isUnit
-- Projective bundles of rank two over an integral scheme
#print axioms AlgebraicGeometry.IsIntegral.of_schemeIso
#print axioms AlgebraicGeometry.isIntegral_of_forall_exists_isIntegral_preimage
#print axioms DCAG.RelativeProj.isIntegral_projectiveBundle
#print axioms DCAG.RelativeProj.pullback_map_comp_tautologicalDatumUniv_ne_zero
-- Projective bundles on projective bundles
#print axioms DCAG.RelativeProj.isHProjective_projectiveBundleToBase_comp
-- Fibres of a projective bundle where the module is generated by one section
#print axioms DCAG.RelativeProj.subsingleton_preimage_of_mem_fittingGeneratorOpen
-- The projective bundle of a module with two generators
#print axioms DCAG.RelativeProj.Scheme.epi_unitPair_fst
#print axioms DCAG.RelativeProj.Scheme.epi_unitPair_snd
#print axioms DCAG.RelativeProj.UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInl
#print axioms DCAG.RelativeProj.UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInr
#print axioms DCAG.RelativeProj.UnitSplitting.mem_splitQuotientComplement_or_mem
#print axioms DCAG.RelativeProj.UnitSplitting.range_subset_splitQuotientComplement_of_isUnit
#print axioms DCAG.RelativeProj.UnitSplitting.unitPairInl
#print axioms DCAG.RelativeProj.UnitSplitting.unitPairInl_kills_iff
#print axioms DCAG.RelativeProj.UnitSplitting.unitPairInr
#print axioms DCAG.RelativeProj.UnitSplitting.unitPairInr_kills_iff
#print axioms DCAG.RelativeProj.exists_isOpenImmersion_generatorOpen
#print axioms DCAG.RelativeProj.exists_solution_of_subsingleton
#print axioms DCAG.RelativeProj.generatorOpen
-- Dehomogenizations of prime homogeneous polynomials
#print axioms DCAG.ProjectiveChart.prime_dehomCoeff
-- Descent of the extension of a morphism
#print axioms AlgebraicGeometry.exists_extension_of_flat_surjective
#print axioms AlgebraicGeometry.exists_section_of_flat_surjective
#print axioms AlgebraicGeometry.isIso_comp_and_comp_eq_of_isSchemeTheoreticallyDominant
-- Fitting ideals of a cokernel
#print axioms AlgebraicGeometry.exact_app_of_isAffineOpen
#print axioms AlgebraicGeometry.fittingIdeal_ideal_eq_minorIdeal
-- The divisor of a morphism of invertible modules
#print axioms AlgebraicGeometry.exists_shortExact_of_factors_iff
#print axioms AlgebraicGeometry.homSection
#print axioms AlgebraicGeometry.isInvertible_hasInverse_inv
#print axioms AlgebraicGeometry.isInvertible_iff_nonempty_hasInverse
#print axioms AlgebraicGeometry.isInvertible_tensor
#print axioms AlgebraicGeometry.pullbackGlobalSections_homSection_eq_zero_iff
-- Actions given on points
#print axioms AlgebraicGeometry.Over.hom_ext_of_points
#print axioms AlgebraicGeometry.Over.isReduced_tensorObj_left
#print axioms AlgebraicGeometry.modObjOfPoints
-- Connected smooth group schemes are varieties
#print axioms AlgebraicGeometry.isVariety_of_smooth_of_grpObj
-- Integrality of a scheme which is locally cut out by few equations
#print axioms AlgebraicGeometry.dense_of_forall_mem_minimalPrimes
#print axioms AlgebraicGeometry.isIntegral_of_charts
#print axioms AlgebraicGeometry.nonempty_ringEquiv_stalk
#print axioms IsLocalCompleteIntersection.isReduced
-- Finiteness of fibres and base change
#print axioms AlgebraicGeometry.Scheme.Hom.finiteFibreLocus_of_isPullback
#print axioms AlgebraicGeometry.Scheme.Hom.finite_comp_preimage_singleton_iff
#print axioms AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton_iff_of_isPullback
#print axioms AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_topologicalKrullDimAt_fiber_eq_zero
-- Normality of a connected scheme along one irreducible component
#print axioms AlgebraicGeometry.Scheme.eq_of_specializes_of_isDomain_stalk
#print axioms AlgebraicGeometry.Scheme.isIntegral_and_isNormal_of_isDiscreteValuationRing
-- Connected schemes satisfying Serre's condition `(S₂)`
#print axioms AlgebraicGeometry.Scheme.eq_univ_of_mem_irreducibleComponents
#print axioms AlgebraicGeometry.Scheme.isConnected_setOf_specializes_ne
#print axioms IsClosed.exists_mem_forall_specializes_eq
-- Duals and pullbacks of morphisms of finite locally free modules
#print axioms AlgebraicGeometry.Scheme.Modules.dualMap_pullback_ne_zero
#print axioms AlgebraicGeometry.Scheme.Modules.eq_zero_of_dualMap_eq_zero
#print axioms AlgebraicGeometry.Scheme.Modules.exists_isColimit_dualMap_dualMap
#print axioms AlgebraicGeometry.Scheme.Modules.exists_isColimit_pullback
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_dualMap_ne_zero
-- Subsheaves of a constant sheaf on an integral scheme
#print axioms AlgebraicGeometry.Scheme.exists_genericSubsheafSection_eq
#print axioms AlgebraicGeometry.Scheme.genericSection_mem_stalkwiseSubmodule_iff
#print axioms AlgebraicGeometry.Scheme.genericSubsheafSection
#print axioms AlgebraicGeometry.Scheme.genericSubsheafι_app
#print axioms AlgebraicGeometry.Scheme.injective_genericSubsheafι_app
#print axioms AlgebraicGeometry.Scheme.mem_range_genericSubsheafι_app_iff
#print axioms AlgebraicGeometry.Scheme.obj_le_of_forall_genericSection_mem
#print axioms AlgebraicGeometry.Scheme.submodule_ext_of_forall_genericSection_mem_iff
-- The sections of the constant sheaf
#print axioms AlgebraicGeometry.Scheme.bijective_genericSection
#print axioms AlgebraicGeometry.Scheme.map_genericSection
#print axioms AlgebraicGeometry.Scheme.smul_genericSection
#print axioms AlgebraicGeometry.Scheme.subsingleton_genericSheaf
-- Subsheaves of the constant sheaf
#print axioms AlgebraicGeometry.Scheme.genericSubsheaf
#print axioms AlgebraicGeometry.Scheme.genericSubsheafι
#print axioms AlgebraicGeometry.Scheme.stalkwiseSubmodule
-- Maps from subsheaves of a constant sheaf to the structure sheaf
#print axioms AlgebraicGeometry.Scheme.exists_cosection_genericSheaf
-- Subsheaves of constant sheaves and dominant morphisms
#print axioms AlgebraicGeometry.Scheme.bijective_genericSubsheafPushforwardHom_app
#print axioms AlgebraicGeometry.Scheme.genericSection_genericSubsheafValue_mem
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardHom
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardIso
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardIso_hom_app
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardSection
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardSection_apply
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardSection_map
#print axioms AlgebraicGeometry.Scheme.genericSubsheafPushforwardSection_smul
#print axioms AlgebraicGeometry.Scheme.genericSubsheafSection_add
#print axioms AlgebraicGeometry.Scheme.genericSubsheafValue
#print axioms AlgebraicGeometry.Scheme.injective_stalkSpecializes_of_injective_app
-- Sections of a module with a morphism to a constant sheaf
#print axioms AlgebraicGeometry.Scheme.genericSection_genericValue
#print axioms AlgebraicGeometry.Scheme.genericStalkCocone
#print axioms AlgebraicGeometry.Scheme.genericStalkImage
#print axioms AlgebraicGeometry.Scheme.genericStalkMap
#print axioms AlgebraicGeometry.Scheme.genericStalkMap_germ
#print axioms AlgebraicGeometry.Scheme.genericStalkMap_smul
#print axioms AlgebraicGeometry.Scheme.genericValue
#print axioms AlgebraicGeometry.Scheme.genericValue_eq_iff
#print axioms AlgebraicGeometry.Scheme.genericValue_map
#print axioms AlgebraicGeometry.Scheme.genericValue_smul
#print axioms AlgebraicGeometry.Scheme.injective_genericStalkMap
#print axioms AlgebraicGeometry.Scheme.injective_genericValue
#print axioms AlgebraicGeometry.Scheme.mem_genericStalkImage_iff
#print axioms AlgebraicGeometry.Scheme.mem_genericStalkImage_iff_exists_stalk
#print axioms AlgebraicGeometry.Scheme.mem_genericStalkImage_iff_of_range_eq
-- The sum of two invertible modules
#print axioms AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_biprod_of_isInvertible
-- The kernel of an invertible quotient of a module of rank two
#print axioms AlgebraicGeometry.Scheme.Modules.exists_dual_kernel
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_two_iso
-- Descent of sheaves supported on a section
#print axioms AlgebraicGeometry.Scheme.Modules.exists_isPullback_subschemeι_of_comap_eq_ker
#print axioms AlgebraicGeometry.Scheme.Modules.exists_section_iso_pushforward_of_isPullback
#print axioms AlgebraicGeometry.Scheme.Modules.isInvertible_of_isInvertible_pullback
#print axioms AlgebraicGeometry.Scheme.Modules.isInvertible_pushforward_of_isPullback
#print axioms AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport_eq_ker_of_iso_pushforward
-- The image of a stalk in the stalk at a generalization
#print axioms AlgebraicGeometry.Scheme.Modules.mem_stalkImage_iff
#print axioms AlgebraicGeometry.Scheme.Modules.smul_mem_stalkImage
#print axioms AlgebraicGeometry.Scheme.Modules.stalkCongrEquiv_apply
#print axioms AlgebraicGeometry.Scheme.Modules.stalkCongrEquiv_smul
#print axioms AlgebraicGeometry.Scheme.Modules.stalkSpecializes_mem_stalkImage
-- Endomorphisms of the free module of rank two
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_biprod_comp_eq_zero_iff
#print axioms AlgebraicGeometry.Scheme.eq_zero_of_unitPairMap_eq_zero
#print axioms AlgebraicGeometry.Scheme.instIsQuasicoherentOpensCarrierCarrierCommRingCatUnitPair
#print axioms AlgebraicGeometry.Scheme.isFiniteLocallyFreeOfRank_unitPair
#print axioms AlgebraicGeometry.Scheme.pullbackUnitPairIso
#print axioms AlgebraicGeometry.Scheme.unitModuleDualIso
#print axioms AlgebraicGeometry.Scheme.unitModuleDualIso_hom_comp_dualMap_unitScalar
#print axioms AlgebraicGeometry.Scheme.unitPair
#print axioms AlgebraicGeometry.Scheme.unitPairDualIso
#print axioms AlgebraicGeometry.Scheme.unitPairDualIso_hom_comp_dualMap_unitPairMap
#print axioms AlgebraicGeometry.Scheme.unitPairMap
-- The Fitting ideals of the cokernel of a two by two matrix
#print axioms AlgebraicGeometry.Scheme.fittingIdeal_ideal_eq_minorIdeal_of_unitPairMap
#print axioms AlgebraicGeometry.Scheme.unitPairMap_app_unitPairSectionsBasis
#print axioms AlgebraicGeometry.Scheme.unitPairSectionsBasis
#print axioms AlgebraicGeometry.Scheme.unitPairSectionsBasis_one
#print axioms AlgebraicGeometry.Scheme.unitPairSectionsBasis_zero
#print axioms AlgebraicGeometry.Scheme.unitPairSectionsEquiv
-- Endomorphisms of the structure sheaf
#print axioms AlgebraicGeometry.Scheme.Modules.not_isZero_of_isInvertible
#print axioms AlgebraicGeometry.Scheme.freePUnitIso
#print axioms AlgebraicGeometry.Scheme.isInvertible_unitModule
#print axioms AlgebraicGeometry.Scheme.pullbackUnitIso_hom_comp_unitScalar_eq_zero_iff
#print axioms AlgebraicGeometry.Scheme.pullback_map_unitScalar
#print axioms AlgebraicGeometry.Scheme.unitModule_end_ext
#print axioms AlgebraicGeometry.Scheme.unitScalar
#print axioms AlgebraicGeometry.Scheme.unitScalar_add
#print axioms AlgebraicGeometry.Scheme.unitScalar_app_one
#print axioms AlgebraicGeometry.Scheme.unitScalar_comp
#print axioms AlgebraicGeometry.Scheme.unitScalar_injective
#print axioms AlgebraicGeometry.Scheme.unitScalar_neg
#print axioms AlgebraicGeometry.Scheme.unitScalar_one
#print axioms AlgebraicGeometry.Scheme.unitScalar_surjective
#print axioms AlgebraicGeometry.Scheme.unitScalar_zero
#print axioms CategoryTheory.Limits.Cofan.ptIsoOfPUnit
#print axioms DCAG.RelativeProj.UnitSplitting.basisMap_freePUnitIso
#print axioms DCAG.RelativeProj.UnitSplitting.ofCoordVector_freePUnitIso
-- Affine charts of an integral scheme over a field
#print axioms AlgebraicGeometry.Scheme.Hom.genericSection_mem_canonicalForms_iff
#print axioms AlgebraicGeometry.Scheme.Hom.isFractionRing_toFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.isScalarTower_toFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.toFunctionField_comp
-- Canonical forms and birational morphisms
#print axioms AlgebraicGeometry.Scheme.bijective_pullbackForms
#print axioms AlgebraicGeometry.Scheme.exists_range_algebraMap_stalk_eq
#print axioms AlgebraicGeometry.Scheme.genericSection_mem_pushforwardCanonicalForms_iff
#print axioms AlgebraicGeometry.Scheme.hasPseudoRationalSingularities_of_isRegular
#print axioms AlgebraicGeometry.Scheme.pullbackForms_mem_integralForms
#print axioms AlgebraicGeometry.Scheme.pushforwardCanonicalForms_eq_iff
#print axioms AlgebraicGeometry.Scheme.pushforwardCanonicalForms_le
-- Pullback of forms is semilinear
#print axioms AlgebraicGeometry.Scheme.pullbackForms_apply
#print axioms AlgebraicGeometry.Scheme.pullbackForms_smul
-- Pullback of forms on the function fields
#print axioms AlgebraicGeometry.Scheme.pullbackForms
-- The map on function fields of a dominant morphism over a field
#print axioms AlgebraicGeometry.Scheme.functionFieldMap_algebraMap
#print axioms AlgebraicGeometry.Scheme.isScalarTower_functionFieldMap
#print axioms AlgebraicGeometry.Scheme.stalkMap_comp_algebraMap
-- The pushforward of the canonical forms and pseudo-rational singularities
#print axioms AlgebraicGeometry.Scheme.HasPseudoRationalSingularities
#print axioms AlgebraicGeometry.Scheme.HasPseudoRationalSingularities.isCohenMacaulay
#print axioms AlgebraicGeometry.Scheme.HasPseudoRationalSingularities.pushforwardCanonicalForms_eq
#print axioms AlgebraicGeometry.Scheme.pushforwardCanonicalForms
-- Canonical forms on a normal variety
#print axioms AlgebraicGeometry.Scheme.exists_genericSection_mem_canonicalForms_iff
#print axioms AlgebraicGeometry.Scheme.genericSection_formGerm_mem_canonicalForms
#print axioms AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff
#print axioms AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_exists_formGerm_eq
#print axioms AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_of_isStalkBasis
#print axioms AlgebraicGeometry.Scheme.injective_formGerm
-- Canonical forms on a normal variety
#print axioms AlgebraicGeometry.Scheme.canonicalForms
-- Canonical forms on an affine open subscheme
#print axioms AlgebraicGeometry.IsAffineOpen.exists_genericSection_mem_canonicalForms_iff_mem_span
#print axioms AlgebraicGeometry.IsAffineOpen.genericSection_mem_canonicalForms_iff
#print axioms AlgebraicGeometry.Scheme.algebraSectionsOfField
#print axioms AlgebraicGeometry.Scheme.isScalarTower_algebraSectionsOfField
#print axioms AlgebraicGeometry.Scheme.isScalarTower_algebraSectionsOfField_stalk
-- The canonical forms as a pushforward from the regular locus
#print axioms AlgebraicGeometry.Scheme.Modules.isIso_restrictAdjunction_unit
#print axioms AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map
#print axioms AlgebraicGeometry.Scheme.bijective_formGermHom_app
#print axioms AlgebraicGeometry.Scheme.formGermHom
#print axioms AlgebraicGeometry.Scheme.formGermHom_app
#print axioms AlgebraicGeometry.Scheme.formGermSection
#print axioms AlgebraicGeometry.Scheme.formGermSection_apply
#print axioms AlgebraicGeometry.Scheme.formGermSection_map
#print axioms AlgebraicGeometry.Scheme.formGermSection_smul
#print axioms AlgebraicGeometry.Scheme.genericSubsheafSection_formGerm_add
#print axioms AlgebraicGeometry.Scheme.isIso_restrictAdjunction_unit_canonicalForms
#print axioms AlgebraicGeometry.Scheme.isIso_restrictFunctor_map_formGermHom
-- Rational forms on two varieties with a common modification
#print axioms AlgebraicGeometry.Scheme.exists_addEquiv_forms_of_isBirational
#print axioms AlgebraicGeometry.Scheme.exists_ringEquiv_addEquiv_forms
#print axioms AlgebraicGeometry.Scheme.mem_integralForms_of_pullbackForms_mem
#print axioms RingHom.exists_comp_eq_of_range_le
-- The common normalization of the closure of a point with values in a function field
#print axioms DCAG.FieldKernels.exists_common_normalization
#print axioms DCAG.FieldKernels.exists_extension_of_isLocalHom
#print axioms DCAG.FieldKernels.exists_extension_stalk
-- The degree on a curve of a module with a map to the structure sheaf
#print axioms AlgebraicGeometry.Scheme.Modules.not_isIso_pullback_map_comp_pullbackUnitIso_hom
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_eq_zero_iff
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_ne_zero
#print axioms AlgebraicGeometry.invertibleCurveDegree_neg_of_cosection
-- Curves through a closed point of an irreducible closed subset
#print axioms AlgebraicGeometry.exists_isCurve_range_subset
#print axioms AlgebraicGeometry.topologicalKrullDim_pos_of_isClosed_singleton
-- Dimensions along a finite morphism of schemes over a field
#print axioms AlgebraicGeometry.isIntegral_residueFieldMap_of_isFinite
#print axioms AlgebraicGeometry.ringKrullDim_stalk_eq_of_isFinite_of_isIso_stalkMap
#print axioms AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isIso_stalkMap
#print axioms AlgebraicGeometry.trdeg_residueField_eq_of_isFinite
-- Differential forms of top degree near a regular point
#print axioms AlgebraicGeometry.Scheme.isTrivializedNear_of_restrict
#print axioms AlgebraicGeometry.Scheme.isTrivializedNear_relativeDifferentialForms
-- Germs of differential forms at the generic point
#print axioms AlgebraicGeometry.Scheme.formGerm_eq_mapExteriorPower
#print axioms AlgebraicGeometry.Scheme.formGerm_formWedge
#print axioms AlgebraicGeometry.Scheme.formGerm_map
#print axioms AlgebraicGeometry.Scheme.formGerm_smul
#print axioms AlgebraicGeometry.Scheme.formStalkEquiv_germ_formWedge
#print axioms AlgebraicGeometry.Scheme.formStalkEquiv_germ_smul
#print axioms AlgebraicGeometry.Scheme.formStalkEquiv_smul
#print axioms AlgebraicGeometry.Scheme.mem_integralForms_stalk_iff_exists_formGerm_eq
-- Germs of differential forms at the generic point
#print axioms AlgebraicGeometry.Scheme.formGerm
#print axioms AlgebraicGeometry.Scheme.formStalkEquiv
-- The stalks of the sheaf of differential forms
#print axioms AlgebraicGeometry.Scheme.exists_formStalkEquiv
-- The form $db_1 \wedge \dots \wedge db_d$
#print axioms AlgebraicGeometry.Scheme.formWedge
-- Lattices of top forms on a normal proper variety
#print axioms AlgebraicGeometry.Scheme.exists_integralForms_eq_span_singleton
#print axioms AlgebraicGeometry.Scheme.integralForms_eq_span_of_forall_smul_mem
#print axioms Submodule.exists_algebraMap_eq_of_smul_mem_span_singleton
-- The coordinate ring of an affine chart in the function field
#print axioms AlgebraicGeometry.Scheme.Hom.exists_germToFunctionField_eq
#print axioms AlgebraicGeometry.Scheme.Hom.functionFieldMap_toFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.inv_toFunctionField_mem_regularAt_iff
#print axioms AlgebraicGeometry.Scheme.Hom.map_comp_appSpec
#print axioms AlgebraicGeometry.Scheme.Hom.preimage_basicOpen_eq
#print axioms AlgebraicGeometry.Scheme.Hom.toFunctionField_appSpec
#print axioms AlgebraicGeometry.Scheme.Hom.toFunctionField_injective
#print axioms AlgebraicGeometry.Scheme.Hom.toFunctionField_mem_regularAt
-- Points of a scheme with values in fields
#print axioms AlgebraicGeometry.Scheme.apply_closedPoint_eq_of_comp_eq
#print axioms AlgebraicGeometry.Scheme.exists_isIso_comp_eq_of_surjective_stalkClosedPointTo
#print axioms AlgebraicGeometry.Scheme.exists_isIso_eq_comp_fromSpecResidueField
#print axioms AlgebraicGeometry.Scheme.isDominant_and_isBirational_of_fromSpecStalk_comp_eq
#print axioms AlgebraicGeometry.Scheme.surjective_stalkClosedPointTo_fromSpecStalk
#print axioms AlgebraicGeometry.Scheme.surjective_stalkClosedPointTo_fromSpecStalk_comp
#print axioms AlgebraicGeometry.Scheme.surjective_stalkClosedPointTo_of_comp_eq
-- Rational functions that are regular at a point
#print axioms AlgebraicGeometry.Scheme.algebraMap_stalkMap
#print axioms AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_regularAt
#print axioms AlgebraicGeometry.Scheme.exists_inv_mem_regularAt_of_sum_eq_one
#print axioms AlgebraicGeometry.Scheme.exists_specializes_of_notMem_isAffineOpen
#print axioms AlgebraicGeometry.Scheme.functionFieldMap_div_mem_regularAt
#print axioms AlgebraicGeometry.Scheme.functionFieldMap_mem_regularAt
#print axioms AlgebraicGeometry.Scheme.germToFunctionField_mem_regularAt
#print axioms AlgebraicGeometry.Scheme.mem_basicOpen_iff_inv_mem_regularAt
#print axioms AlgebraicGeometry.Scheme.mem_regularAt
#print axioms AlgebraicGeometry.Scheme.mem_regularAt_of_forall_coheight_eq_one
#print axioms AlgebraicGeometry.Scheme.regularAt
#print axioms AlgebraicGeometry.Scheme.regularAt_mono
-- The Jacobian criterion for a quotient of a polynomial ring over a field
#print axioms IsRegularLocalRing.localization_atPrime_of_away
#print axioms MvPolynomial.isRegularLocalRing_localization_of_det_pderiv_notMem
#print axioms MvPolynomial.isRegularLocalRing_localization_of_pderiv_notMem
-- Normality and dimension on an affine open subscheme
#print axioms AlgebraicGeometry.isDomain_of_isOpenImmersion
#print axioms AlgebraicGeometry.isIntegrallyClosed_stalk_of_isNormalRing
#print axioms AlgebraicGeometry.isNormalRing_of_isIntegrallyClosed_stalk
#print axioms AlgebraicGeometry.ringKrullDim_eq_of_isOpenImmersion
-- The normalization of an integral closed subscheme
#print axioms AlgebraicGeometry.Scheme.exists_normalization_closure_singleton
#print axioms AlgebraicGeometry.Scheme.isIntegral_normalizationSchemeOverField
#print axioms AlgebraicGeometry.Scheme.isIso_stalkMap_normalizationOverField_comp
#print axioms AlgebraicGeometry.Scheme.normalizationOverField_comp_isClosedImmersion
#print axioms AlgebraicGeometry.Scheme.normalizationOverField_genericPoint
-- Differential forms at a regular point of a variety
#print axioms AlgebraicGeometry.Scheme.essFiniteType_stalk
#print axioms AlgebraicGeometry.Scheme.exists_kaehlerDifferentialStalkEquiv
#print axioms AlgebraicGeometry.Scheme.finrank_kaehlerDifferential_functionField
#print axioms AlgebraicGeometry.Scheme.free_and_finrank_kaehlerDifferential_stalk_of_smooth_restrict
#print axioms AlgebraicGeometry.Scheme.free_exteriorPower_and_injective_of_isRegularLocalRing_stalk
#print axioms AlgebraicGeometry.Scheme.isScalarTower_algebraStalkOfField
#print axioms AlgebraicGeometry.Scheme.trdeg_functionField_eq
-- Differential forms at a regular point of a variety
#print axioms AlgebraicGeometry.Scheme.algebraStalkOfField
-- Rational functions on a normal proper variety which are regular in codimension one
#print axioms AlgebraicGeometry.Scheme.exists_algebraMap_eq_of_forall_coheight_eq_one
-- The smooth locus of a normal variety
#print axioms AlgebraicGeometry.exists_opens_smoothOfRelativeDimension_of_isNormal
#print axioms AlgebraicGeometry.isRegularLocalRing_stalk_of_coheight_le_one
#print axioms AlgebraicGeometry.IsAffineOpen.exists_coheight_eq_one_specializes
#print axioms AlgebraicGeometry.complementCycle_apply_of_notMem
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.exists_principalCycle_eq_of_factorial
#print axioms AlgebraicGeometry.linearization_cocycle
#print axioms AlgebraicGeometry.exists_linearization
#print axioms AlgebraicGeometry.exists_apply_eq_add_orderAt
#print axioms AlgebraicGeometry.finite_setOf_coheight_eq_one_mem_notMem
#print axioms AlgebraicGeometry.stalkSpecializes_stalkMap_eq_genericPullback_of_germ
#print axioms AlgebraicGeometry.orderAt_genericPullback_fst_torusMap
-- Bounded complexes with coherent cohomology
#print axioms DCAG.Duality.boundedCoherent
#print axioms DCAG.Duality.boundedCoherent_le_of_single
#print axioms DCAG.Duality.boundedCoherent_pullback_of_flat
#print axioms DCAG.Duality.boundedCoherent_pullback_of_regular
#print axioms DCAG.Duality.boundedCoherent_pushforward
-- Derived direct images of modules along closed immersions
#print axioms DCAG.Duality.isZero_of_isZero_pushforward_of_isAffineHom
#print axioms DCAG.Duality.nonempty_iso_single_shift_of_pushforward_iso
-- The counit of the right adjoint of the direct image from a divisor
#print axioms DCAG.Duality.exists_distinguished_counit_properShriek
#print axioms DCAG.Duality.nonempty_pushforward_properShriek
-- The cone of the unit for a divisor
#print axioms DCAG.Duality.exists_distinguished_properShriek_pushforward
#print axioms DCAG.Duality.nonempty_cone_unit_properShriek_iso
-- The unit of the derived restriction to a divisor
#print axioms DCAG.Duality.exists_distinguished_unit_of_shortExact
-- The structure sheaves of points
#print axioms DCAG.Duality.pointSheaf
#print axioms DCAG.Duality.isZero_of_forall_pointSheaf
#print axioms DCAG.Duality.exists_pushforward_iso_pointSheaf
#print axioms DCAG.Duality.nonempty_pointSheaf_tensor_iso
#print axioms DCAG.Duality.nonempty_pullback_pointSheaf_iso
-- A divisor of class $\mathcal{O}(1, 1)$ in the product of two projective line bundles
#print axioms DCAG.Duality.isEquivalenceOn_orlovPart_of_two
#print axioms DCAG.Duality.isEquivalenceOn_pull_push_of_two
-- Divisors of degree one in a projective line bundle
#print axioms DCAG.Duality.exists_distinguished_unit_of_isEffectiveCartierDivisor
#print axioms DCAG.Duality.isZero_of_isZero_pushforward_of_degree_one
#print axioms DCAG.Duality.isIso_unit_app_of_degree_one
-- The incidence hypersurface of two projective line bundles
#print axioms DCAG.Duality.exists_incidenceHypersurface_projectiveBundle
#print axioms DCAG.Duality.hasRegularCodimension_inverseImage_left
#print axioms DCAG.Duality.hasRegularCodimension_inverseImage_right
#print axioms DCAG.Duality.isIso_incidence_left
#print axioms DCAG.Duality.isIso_incidence_right
-- The equivalence of two zero loci in projective line bundles
#print axioms DCAG.Duality.exists_isDualizing_of_field
#print axioms DCAG.Duality.isEquivalenceOn_pull_push_of_divisorSheaf_iso
#print axioms DCAG.Duality.isEquivalenceOn_pull_push_of_isZeroLocus
-- The class of an incidence divisor
#print axioms DCAG.Duality.exists_factor_of_isZeroLocus
#print axioms DCAG.Duality.isLocallyPrincipal_ker_incidence
#print axioms DCAG.Duality.nonempty_divisorSheaf_incidence_iso
-- The incidence hypersurface
#print axioms DCAG.Duality.exists_incidenceHypersurface
-- Orlov's decomposition for a divisor of degree one in a projective line bundle
#print axioms DCAG.Duality.boundedCoherent_le_pullback_orlovPart
#print axioms DCAG.Duality.boundedCoherent_le_orlovPart_pullback
-- Orlov's functor for a divisor in a projective line bundle
#print axioms DCAG.Duality.isIso_unit_orlovFunctor
#print axioms DCAG.Duality.isEquivalenceOn_push_restrict
#print axioms DCAG.Duality.isZero_push_orlovPart_tensor
#print axioms DCAG.Duality.essImage_pullback_le_rightOrthogonal
-- Projective line bundles
#print axioms DCAG.Duality.IsProjectiveLineBundle
#print axioms DCAG.Duality.IsProjectiveLineBundle.of_isPullback
#print axioms DCAG.Duality.IsProjectiveLineBundle.isIso_unit_app
#print axioms DCAG.Duality.IsProjectiveLineBundle.isZero_pushforward_inv
#print axioms DCAG.Duality.IsProjectiveLineBundle.exists_pushforward_inv_sq
#print axioms DCAG.Duality.IsProjectiveLineBundle.isZero_of_isZero_pushforward
-- The dimension of a projective line bundle
#print axioms DCAG.Duality.IsProjectiveLineBundle.isIntegral
#print axioms DCAG.Duality.IsProjectiveLineBundle.topologicalKrullDim_eq
-- The rotation triangle of a divisor of degree one
#print axioms DCAG.Duality.exists_distinguished_rotation
-- Base change on the derived categories with quasi-coherent cohomology
#print axioms DCAG.Duality.pushforwardCompIso
#print axioms DCAG.Duality.torIndependentBaseChangeIso
#print axioms DCAG.Duality.isZero_pullback_pushforward_of_disjoint
-- Morphisms from the closed points detect bounded coherent complexes
#print axioms DCAG.Duality.TwistedInverseImageDuality.subsingleton_hom_pull_dual
#print axioms DCAG.Duality.TwistedInverseImageDuality.isZero_standard_of_forall_closedPoint
-- A bounded complex is generated by its cohomology objects
#print axioms DerivedCategory.prop_of_forall_homology
-- The braiding of a tensor product of sheaves of modules
#print axioms DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap_app_toTensorSheafSection
-- The hypersurface of a section as the projective bundle of its cokernel
#print axioms DCAG.RelativeProj.isZeroLocus_projectiveBundleMapOfEpi
#print axioms DCAG.RelativeProj.exists_iso_projectiveBundle_of_isZeroLocus
-- The dimension of a projective bundle
#print axioms DCAG.RelativeProj.topologicalKrullDim_projectiveBundle
-- The dimension of the fibre product of two projective bundles
#print axioms DCAG.RelativeProj.exists_isPullback_projToSpecCoeff
#print axioms DCAG.RelativeProj.exists_isClosedImmersion_of_rank_two
#print axioms DCAG.RelativeProj.topologicalKrullDim_fibreProduct_eq_two
-- The incidence hypersurface as a projective bundle over both sides
#print axioms DCAG.RelativeProj.hasRegularCodimension_leftSection
#print axioms DCAG.RelativeProj.isIso_morphismRestrict_leftSection
#print axioms DCAG.RelativeProj.hasRegularCodimension_rightSection
#print axioms DCAG.RelativeProj.isIso_morphismRestrict_rightSection
-- Effective Cartier divisors on Cohen–Macaulay schemes
#print axioms AlgebraicGeometry.isEffectiveCartierDivisor_of_ringKrullDim_stalk_lt
#print axioms AlgebraicGeometry.isCohenMacaulay_and_ringKrullDim_stalk_of_isEffectiveCartierDivisor
-- Two divisors in a hypersurface
#print axioms AlgebraicGeometry.torIndependent_of_topologicalKrullDim
-- The inclusion of an effective Cartier divisor is a regular immersion
#print axioms DCAG.Divisors.isRegularImmersion_of_isEffectiveCartierDivisor
-- The class of the divisor of a morphism of invertible modules
#print axioms AlgebraicGeometry.IsZeroLocus
#print axioms AlgebraicGeometry.isEffectiveCartierDivisor_ker_of_isZeroLocus
#print axioms AlgebraicGeometry.nonempty_divisorSheaf_iso_of_isZeroLocus
#print axioms AlgebraicGeometry.exists_shortExact_ker_of_isEffectiveCartierDivisor
-- Closed subschemes given by a regular sequence
#print axioms AlgebraicGeometry.HasRegularCodimension
#print axioms AlgebraicGeometry.hasRegularCodimension_iff_ringKrullDim
#print axioms AlgebraicGeometry.HasRegularCodimension.of_isPullback
#print axioms AlgebraicGeometry.HasRegularCodimension.isEffectiveCartierDivisor
-- Regular sections of modules of rank two
#print axioms AlgebraicGeometry.IsZeroLocus.hasRegularCodimension
#print axioms AlgebraicGeometry.IsZeroLocus.isIso_projectiveBundleToBase_morphismRestrict
-- The cokernel of a section of a module of rank two
#print axioms AlgebraicGeometry.isFiniteLocallyFreeOfRank_one_pullback_cokernel
#print axioms AlgebraicGeometry.IsZeroLocus.ker_eq_fittingIdeal
#print axioms AlgebraicGeometry.IsZeroLocus.exists_stalk_ker_eq_span_pair
-- Divisors that stay divisors after base change
#print axioms AlgebraicGeometry.torIndependent_of_isEffectiveCartierDivisor
-- Zero loci of morphisms of modules
#print axioms AlgebraicGeometry.IsZeroLocus.of_comp
#print axioms AlgebraicGeometry.IsZeroLocus.of_isPullback
#print axioms AlgebraicGeometry.exists_isZeroLocus
#print axioms AlgebraicGeometry.IsZeroLocus.kernel_lift
-- Morphisms which are isomorphisms over an open subset
#print axioms AlgebraicGeometry.isPullback_fromSpecResidueField
#print axioms AlgebraicGeometry.torIndependent_fromSpecResidueField
-- Surjective endomorphisms of coherent sheaves
#print axioms DCAG.AlgebraicGeometry.isIso_of_epi_of_isCoherent
-- The double dual of a pullback
#print axioms DCAG.Chow.pullback_map_toDoubleDual
-- The dual of a pullback along a composition
#print axioms DCAG.Chow.pullbackDualMap_comp
-- The incidence morphism of two quotients
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_dualMap_eq_zero_iff
#print axioms AlgebraicGeometry.Scheme.Modules.dualQuotient
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_dualQuotient_comp_eq_zero_iff
-- The two descriptions of the incidence hypersurface
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_dualQuotient
#print axioms AlgebraicGeometry.Scheme.Modules.leftSection
#print axioms AlgebraicGeometry.Scheme.Modules.rightSection
#print axioms AlgebraicGeometry.Scheme.Modules.pullbackPairing_leftSection_eq_zero_iff
-- Pullback of the kernel of an invertible quotient
#print axioms AlgebraicGeometry.Scheme.Modules.mono_pullback_map_kernel_ι
#print axioms AlgebraicGeometry.Scheme.Modules.pullback_map_kernel_lift_eq_zero_iff
-- The dimension of a scheme covered by subschemes
#print axioms AlgebraicGeometry.topologicalKrullDim_le_of_forall_exists_surjectiveOnStalks
-- Closed subschemes of expected codimension
#print axioms AlgebraicGeometry.ringKrullDim_stalk_add_le_of_isClosedImmersion
-- The fibre product of the determinantal partners
#print axioms DCAG.DeterminantalPartners.topologicalKrullDim_projectiveThreeSpace
#print axioms DCAG.DeterminantalPartners.isRegular_projectiveThreeSpace
#print axioms DCAG.DeterminantalPartners.vertex
#print axioms DCAG.DeterminantalPartners.exists_isPullback_vertex_first
#print axioms DCAG.DeterminantalPartners.exists_isPullback_vertex_second
#print axioms DCAG.DeterminantalPartners.topologicalKrullDim_first
#print axioms DCAG.DeterminantalPartners.topologicalKrullDim_second
#print axioms DCAG.DeterminantalPartners.topologicalKrullDim_fibreProduct
-- The right adjoint of the direct image from a divisor
#print axioms DCAG.CayleyTrick.exists_distinguished_counit
-- Semiorthogonal decompositions for a projective line bundle in a divisor
#print axioms DCAG.CayleyTrick.isIso_comp_unit_of_cone
#print axioms DCAG.CayleyTrick.extensionProduct_pull_divisorPart
#print axioms DCAG.CayleyTrick.extensionProduct_divisorPart_pull
-- Comparison of two parts of a triangulated category
#print axioms CategoryTheory.ObjectProperty.isEquivalenceOn_of_semiorthogonal
-- Comparison of two parts for a divisor in a product of two projective line bundles
#print axioms DCAG.CayleyTrick.isEquivalenceOn_of_two_projectiveLineBundles
