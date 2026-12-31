/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the modules of `DerivedCategoriesAndAlgebraicGeometryFull` on divisors and
birational morphisms

The `#print axioms` lines of the declarations of the modules of
`library/lean/DerivedCategoriesAndAlgebraicGeometryFull.lean` on schemes
for [Lan26m]: divisors, birational and regular morphisms, ramification, Kummer algebras and duality;
each must report only `propext`, `Classical.choice` and `Quot.sound`.  It needs the full AxiomMath
build.
-/
-- (`library/SchemeTheory/Divisors/GenericFunctions/`,
-- `library/SchemeTheory/Divisors/WeilDivisor/`,
-- `library/SchemeTheory/Divisors/RatCartier/`)
#print axioms AlgebraicGeometry.Scheme.componentGenericPoint_specializes
#print axioms AlgebraicGeometry.Scheme.exists_isIntegral_opens_mem
#print axioms AlgebraicGeometry.Scheme.genericPoint_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.genericPoint_opens_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.eq_genericPoint_of_specializes
#print axioms AlgebraicGeometry.Scheme.eq_componentGenericPoint
#print axioms AlgebraicGeometry.Scheme.isField_stalk_of_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.isFractionRing_stalk_of_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_apply
#print axioms AlgebraicGeometry.Scheme.orderAt_of_coheight_ne_one
#print axioms AlgebraicGeometry.Scheme.orderAt_eq
#print axioms AlgebraicGeometry.Scheme.genericOrdHom_ne_zero
#print axioms AlgebraicGeometry.Scheme.orderAt_one
#print axioms AlgebraicGeometry.Scheme.orderAt_congr
#print axioms AlgebraicGeometry.Scheme.orderAt_eq_zero_of_apply_eq_zero
#print axioms AlgebraicGeometry.Scheme.orderAt_eq_zero_of_isUnit
#print axioms AlgebraicGeometry.Scheme.orderAt_mul
#print axioms AlgebraicGeometry.Scheme.isUnit_iff_forall_ne_zero
#print axioms AlgebraicGeometry.Scheme.orderAt_units_inv
#print axioms AlgebraicGeometry.Scheme.orderAt_pow
#print axioms AlgebraicGeometry.Scheme.genericFunctionsEquiv_apply
#print axioms AlgebraicGeometry.Scheme.orderAt_eq_ord
#print axioms AlgebraicGeometry.Scheme.coheight_apply_of_isIso_stalkMap
#print axioms AlgebraicGeometry.Scheme.genericOrdHom_stalkMap
#print axioms AlgebraicGeometry.Scheme.orderAt_genericPullback
#print axioms AlgebraicGeometry.Scheme.mem_range_stalkSpecializes_iff
#print axioms AlgebraicGeometry.Scheme.orderAt_opens
#print axioms AlgebraicGeometry.Scheme.orderAt_nonneg_iff
#print axioms AlgebraicGeometry.Scheme.min_orderAt_le_orderAt_add
#print axioms AlgebraicGeometry.Scheme.mem_range_stalkSpecializes_of_forall_orderAt_nonneg
#print axioms AlgebraicGeometry.Scheme.orderAt_genericPullback_mono
#print axioms AlgebraicGeometry.Scheme.injective_stalkSpecializes_of_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.eq_of_forall_germ_genericPoints_eq
#print axioms AlgebraicGeometry.Scheme.exists_opens_section_of_forall_orderAt_nonneg
#print axioms AlgebraicGeometry.Scheme.exists_section_iff_forall_orderAt_nonneg
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.mapRange
#print axioms AlgebraicGeometry.AlgebraicCycle.toRat_apply
#print axioms AlgebraicGeometry.AlgebraicCycle.roundUp_apply
#print axioms AlgebraicGeometry.AlgebraicCycle.roundDown_apply
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.toRat
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.roundUp
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.roundDown
#print axioms AlgebraicGeometry.AlgebraicCycle.coe_closedSupport
#print axioms AlgebraicGeometry.AlgebraicCycle.mem_closedSupport_iff
#print axioms AlgebraicGeometry.Scheme.exists_mem_nhds_finite_support_orderAt
#print axioms AlgebraicGeometry.principalCycle_apply
#print axioms AlgebraicGeometry.isWeilDivisor_principalCycle
#print axioms AlgebraicGeometry.principalCycle_eq
#print axioms AlgebraicGeometry.principalCycle_mul
#print axioms AlgebraicGeometry.IsDivisorSection.congr
#print axioms AlgebraicGeometry.IsDivisorSection.mono
#print axioms AlgebraicGeometry.IsDivisorSection.add
#print axioms AlgebraicGeometry.IsDivisorSection.mul
#print axioms AlgebraicGeometry.IsDivisorSection.orderAt_nonneg
#print axioms AlgebraicGeometry.IsRatCartier.isWeilDivisor
#print axioms AlgebraicGeometry.isRatCartier_principalCycle
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_ne_zero
#print axioms AlgebraicGeometry.IsLocalEquation.mul_orderAt_genericPullback
#print axioms AlgebraicGeometry.existsUnique_ratCartierPullback
#print axioms AlgebraicGeometry.isLocalEquation_ratCartierPullback
#print axioms AlgebraicGeometry.isRatCartier_ratCartierPullback
#print axioms AlgebraicGeometry.ratCartierPullback_apply_nonneg
#print axioms AlgebraicGeometry.ratCartierPullback_nonneg
#print axioms AlgebraicGeometry.closedSupport_ratCartierPullback_subset
#print axioms AlgebraicGeometry.ratCartierPullback_apply_of_isIso_stalkMap
#print axioms AlgebraicGeometry.ratCartierPullback_strictTransform
-- (`library/SchemeTheory/Divisors/Ramification/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.ramificationIndex
#print axioms AlgebraicGeometry.finitePullback
-- (`library/SchemeTheory/Divisors/Ramification/Basic.lean`):
#print axioms AlgebraicGeometry.coheight_apply_of_isFinite
#print axioms AlgebraicGeometry.finite_setOf_coheight_eq_one_and_exists
#print axioms AlgebraicGeometry.orderAt_genericPullback_eq_ramificationIndex_mul
#print axioms AlgebraicGeometry.ratCartierPullback_eq_and_isRatCartier
#print axioms AlgebraicGeometry.coheight_apply_le_of_generalizingMap
#print axioms AlgebraicGeometry.strictMono_of_isFinite
#print axioms AlgebraicGeometry.exists_specializes_apply_eq_of_isFinite
#print axioms DCAG.DiscreteValuationRing.Ramification.ordFrac_map
#print axioms AlgebraicGeometry.injective_stalkMap_of_mapsTo_genericPoints
#print axioms AlgebraicGeometry.one_le_ramificationIndex
#print axioms AlgebraicGeometry.genericOrdHom_stalkMap_eq_pow
#print axioms AlgebraicGeometry.finitePullback_apply
#print axioms AlgebraicGeometry.isWeilDivisor_finitePullback
#print axioms AlgebraicGeometry.ratCartierPullback_eq_finitePullback
-- (`library/Preliminaries/CommutativeAlgebra/RegularLocalRing/ParameterTransfer.lean`):
#print axioms IsRegularLocalRing.of_card_le_ringKrullDim
#print axioms IsRegularLocalRing.exists_span_sumElim_eq_maximalIdeal
#print axioms IsLocalRing.span_sumElim_eq_maximalIdeal
#print axioms IsLocalRing.span_range_toCotangent_eq_top_iff
-- (`library/Preliminaries/CommutativeAlgebra/KummerAlgebra/Defs.lean`):
#print axioms KummerAlgebra.root
#print axioms KummerAlgebra
#print axioms IsPartOfRegularParametersAt
-- (`library/Preliminaries/CommutativeAlgebra/KummerAlgebra/Basic.lean`):
#print axioms KummerAlgebra.algHom_ext_iff
#print axioms KummerAlgebra.lift
#print axioms KummerAlgebra.optionEquiv
#print axioms KummerAlgebra.free_and_finite
#print axioms KummerAlgebra.etale
#print axioms KummerAlgebra.splitEquiv
#print axioms KummerAlgebra.isLocalization_map
#print axioms KummerAlgebra.map
#print axioms KummerAlgebra.root_pow
#print axioms KummerAlgebra.lift_root
#print axioms KummerAlgebra.algHom_ext
#print axioms KummerAlgebra.induction_on
#print axioms KummerAlgebra.ofSome
#print axioms KummerAlgebra.congrEquiv
#print axioms KummerAlgebra.isEmptyEquiv
#print axioms KummerAlgebra.root_mem_iff
#print axioms KummerAlgebra.ofSubtype
#print axioms KummerAlgebra.ofSubtype_root
#print axioms KummerAlgebra.algebraOfSubtype
#print axioms KummerAlgebra.baseChangeEquiv
#print axioms KummerAlgebra.map_root
-- (`library/Preliminaries/CommutativeAlgebra/KummerAlgebra/Cyclic.lean`):
#print axioms KummerAlgebra.exists_algHom_adjoinRoot_tensorProduct
#print axioms KummerAlgebra.exists_algHom_tensorProduct_root
#print axioms KummerAlgebra.root_none_mul_prod_pow
#print axioms KummerAlgebra.nonempty_basis
#print axioms KummerAlgebra.nontrivial_tensorProduct
#print axioms KummerAlgebra.exists_injective_algHom
#print axioms KummerAlgebra.exists_injective_finite_algHom
#print axioms AdjoinRoot.injective_of_exists_algHom
-- (`library/Preliminaries/CommutativeAlgebra/RegularLocalRing/LocalEquations.lean`):
#print axioms UniqueFactorizationMonoid.exists_eq_unit_mul_prod_pow
#print axioms IsLocalRing.linearIndependent_toCotangent_of_embedding
#print axioms isPartOfRegularParametersAt_of_embedding
-- (`library/SchemeTheory/Divisors/StrictNormalCrossings/LocalEquations.lean`):
#print axioms AlgebraicGeometry.IsAffineOpen.height_primeIdealOf
#print axioms AlgebraicGeometry.notMem_basicOpen_iff_of_ideal_eq_span
#print axioms AlgebraicGeometry.exists_affineOpens_ideal_eq_span_of_stalk_eq_span
#print axioms AlgebraicGeometry.isPartOfRegularParametersAt_of_ideal_eq_span
#print axioms AlgebraicGeometry.exists_affineOpens_eq_unit_mul_prod_pow
#print axioms AlgebraicGeometry.exists_germ_eq_unit_mul_prod_pow
-- (`library/SchemeTheory/MorphismsOfSchemes/KummerCover/Chart.lean`):
#print axioms AlgebraicGeometry.exists_isFinite_surjective_pullback_normalization
#print axioms AlgebraicGeometry.exists_ringHom_specOfFunctionField
#print axioms AlgebraicGeometry.exists_isFinite_surjective_pullback_normalizationIn
#print axioms AlgebraicGeometry.exists_isFinite_surjective_of_eq_unit_mul_prod_pow
#print axioms AlgebraicGeometry.exists_isFinite_surjective_kummerCover_eq
-- (`library/Preliminaries/CommutativeAlgebra/KummerAlgebra/Local.lean`):
#print axioms KummerAlgebra.instIsScalarTowerVanishingPart_1
#print axioms KummerAlgebra.instIsScalarTowerVanishingPart
#print axioms KummerAlgebra.isLocalRing_of_forall_mem
#print axioms KummerAlgebra.maximalIdeal_eq_rootIdeal
#print axioms KummerAlgebra.rootIdeal
#print axioms KummerAlgebra.isRegularLocalRing_vanishingPart
#print axioms KummerAlgebra.vanishingPart
#print axioms KummerAlgebra.isRegularLocalRing_and_linearIndependent
#print axioms KummerAlgebra.exists_sub_algebraMap_mem_rootIdeal
#print axioms KummerAlgebra.rootIdeal_ne_top
#print axioms KummerAlgebra.isMaximal_rootIdeal
#print axioms KummerAlgebra.eq_rootIdeal_of_isMaximal
#print axioms KummerAlgebra.ringKrullDim_eq
#print axioms KummerAlgebra.span_root_sumElim_eq
#print axioms KummerAlgebra.etale_vanishingPart
#print axioms KummerAlgebra.free_vanishingPart
#print axioms KummerAlgebra.algebraVanishingPart
#print axioms KummerAlgebra.isLocalHom_vanishingPart
#print axioms KummerAlgebra.flat_vanishingPart
#print axioms KummerAlgebra.isField_closedFibre
#print axioms KummerAlgebra.exists_span_vanishingPart
#print axioms KummerAlgebra.span_eq_maximalIdeal_of_isLocalization
-- (`library/Preliminaries/CommutativeAlgebra/KummerAlgebra/Regular.lean`):
#print axioms KummerAlgebra.isRegularRing
#print axioms KummerAlgebra.isPartOfRegularParametersAt_root
#print axioms KummerAlgebra.isRegularSystemOfParameters_of_forall_notMem
#print axioms isPartOfRegularParametersAt_iff
#print axioms KummerAlgebra.isRegularLocalRing_and_linearIndependent_of_isLocalization
#print axioms KummerAlgebra.isRegularLocalRing_and_linearIndependent_localization
#print axioms KummerAlgebra.isRegularLocalRing_and_isPartOfRegularParametersAt_root
#print axioms IsLocalRing.IsRegularSystemOfParametersList.perm
#print axioms IsLocalRing.IsRegularSystemOfParametersList.exists_perm_prod_take_eq
#print axioms IsLocalRing.IsRegularSystemOfParametersList.length_eq_spanFinrank
#print axioms IsLocalRing.IsRegularSystemOfParametersList.prime_get
#print axioms IsLocalRing.IsRegularSystemOfParametersList.eq_of_get_dvd_get
#print axioms IsLocalRing.IsRegularSystemOfParametersList.iInf_span_singleton_get
#print axioms AlgebraicGeometry.eq_of_specializes_of_coheight_le_one
#print axioms AlgebraicGeometry.isRegular_subscheme_vanishingIdeal_closure
#print axioms AlgebraicGeometry.isEffectiveCartierDivisor_vanishingIdeal_closure
#print axioms AlgebraicGeometry.isPrime_stalk_vanishingIdeal_closure
#print axioms AlgebraicGeometry.specializes_of_stalk_vanishingIdeal_closure_le
#print axioms AlgebraicGeometry.stalk_vanishingIdeal_eq_iInf
#print axioms AlgebraicGeometry.stalk_vanishingIdeal_closure_eq_comap
#print axioms AlgebraicGeometry.ratCartierPullback_apply_eq_sum
#print axioms AlgebraicGeometry.exists_ratCartierPullback_apply_eq_sum
#print axioms AlgebraicGeometry.finite_of_coe_eq_biUnion_closure
#print axioms AlgebraicGeometry.hasStrictNormalCrossingsSupport_iff
#print axioms AlgebraicGeometry.HasStrictNormalCrossingsSupport.mono
-- (`library/SchemeTheory/Divisors/DivisorSheaf/Defs.lean`):
#print axioms AlgebraicGeometry.divisorSections
#print axioms AlgebraicGeometry.divisorSubsheaf
#print axioms AlgebraicGeometry.divisorSheaf
#print axioms AlgebraicGeometry.divisorSheafValues
-- (`library/SchemeTheory/Divisors/DivisorSheaf/Multiples.lean`):
#print axioms AlgebraicGeometry.isLocalEquation_zero_one
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.isWeilDivisor
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.add
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.zero
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.neg
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.nsmul
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.isInvertible_divisorSheaf
#print axioms AlgebraicGeometry.nonempty_unit_iso_divisorSheaf_zero
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.nonempty_tensorPower_iso
-- (`library/SchemeTheory/Divisors/GenericFunctions/Basic.lean`):
#print axioms AlgebraicGeometry.Scheme.genericFunctionsEquiv
-- (`library/SchemeTheory/Divisors/GenericFunctions/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.GenericFunctions
#print axioms AlgebraicGeometry.Scheme.genericOrdHom
#print axioms AlgebraicGeometry.Scheme.orderAt
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback
-- (`library/SchemeTheory/Divisors/GenericFunctions/GenericPoints.lean`):
#print axioms AlgebraicGeometry.Scheme.componentGenericPoint
-- (`library/SchemeTheory/Divisors/GenericFunctions/Sheaf.lean`):
#print axioms AlgebraicGeometry.Scheme.genericFunctionsSheaf
#print axioms AlgebraicGeometry.Scheme.genericPointStalkModuleValue
#print axioms AlgebraicGeometry.Scheme.genericValues
-- (`library/SchemeTheory/Divisors/GenericFunctions/Units.lean`):
#print axioms AlgebraicGeometry.Scheme.exists_units_apply_eq
#print axioms AlgebraicGeometry.Scheme.orderAtHom
#print axioms AlgebraicGeometry.Scheme.orderAtHom_apply
#print axioms AlgebraicGeometry.Scheme.orderAt_units_mul
#print axioms AlgebraicGeometry.Scheme.orderAt_units_zpow
#print axioms AlgebraicGeometry.Scheme.stalkSpecializes_apply_eq
#print axioms AlgebraicGeometry.Scheme.orderAt_eq_zero_of_isUnit_of_specializes
#print axioms AlgebraicGeometry.Scheme.orderAt_eq_one_of_irreducible
#print axioms AlgebraicGeometry.Scheme.exists_isUnit_stalkSpecializes_eq
#print axioms AlgebraicGeometry.Scheme.exists_units_irreducible_stalkSpecializes_eq
-- (`library/SchemeTheory/Divisors/RatAmple/Basic.lean`):
#print axioms AlgebraicGeometry.isRelativelyAmple_iff_isAmple_of_isAffine
#print axioms AlgebraicGeometry.AlgebraicCycle.nsmul_eq_nsmul_of_toRat_eq
#print axioms AlgebraicGeometry.IsRatAmple.isRatCartier
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.isAmple_divisorSheaf_nsmul_iff
#print axioms AlgebraicGeometry.isRatAmple_iff_isAmple_divisorSheaf
#print axioms AlgebraicGeometry.relativeCurveDegree_eq_intersectionNumber
#print axioms AlgebraicGeometry.invertibleCurveDegree_divisorSheaf_add
#print axioms AlgebraicGeometry.invertibleCurveDegree_divisorSheaf_nsmul
#print axioms AlgebraicGeometry.relativeCurveDegree_eq_of_toRat_eq
#print axioms AlgebraicGeometry.relativeCurveDegree_add
#print axioms AlgebraicGeometry.relativeCurveDegree_pos
-- (`library/SchemeTheory/Divisors/RatAmple/Defs.lean`):
#print axioms AlgebraicGeometry.IsRatAmple
#print axioms AlgebraicGeometry.relativeCurveDegree
-- (`library/SchemeTheory/Divisors/RatCartier/Additive.lean`):
#print axioms AlgebraicGeometry.IsLocalEquation.add
#print axioms AlgebraicGeometry.IsLocalEquation.nsmul
#print axioms AlgebraicGeometry.IsRatCartier.add
#print axioms AlgebraicGeometry.IsRatCartier.nsmul
#print axioms AlgebraicGeometry.ratCartierPullback_add
#print axioms AlgebraicGeometry.ratCartierPullback_nsmul
#print axioms AlgebraicGeometry.ratCartierPullback_principalCycle
-- (`library/SchemeTheory/Divisors/RatCartier/Defs.lean`):
#print axioms AlgebraicGeometry.IsLocalEquation
#print axioms AlgebraicGeometry.IsRatCartier
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal
-- (`library/SchemeTheory/Divisors/RatCartier/Pullback/Defs.lean`):
#print axioms AlgebraicGeometry.ratCartierPullback
-- (`library/SchemeTheory/Divisors/RatCartier/Regular.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.finite_support_of_compactSpace
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.exists_isLocalEquation_one
#print axioms AlgebraicGeometry.isRatCartier_of_isRegular
#print axioms AlgebraicGeometry.Scheme.orderAt_eq_one_and_eq_zero_of_comap_eq_span
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_apply_eq_stalkSpecializes
#print axioms AlgebraicGeometry.Scheme.one_le_orderAt_genericPullback
-- (`library/SchemeTheory/Divisors/RegularPullback/Basic.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.regularPullback_apply
#print axioms AlgebraicGeometry.AlgebraicCycle.isWeilDivisor_regularPullback
#print axioms AlgebraicGeometry.AlgebraicCycle.regularPullback_mapRange
#print axioms AlgebraicGeometry.AlgebraicCycle.roundUp_regularPullback
#print axioms AlgebraicGeometry.AlgebraicCycle.finite_support_regularPullback
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.mapsTo_genericPoints
#print axioms AlgebraicGeometry.Scheme.stalkSpecializes_stalkMap_eq_genericPullback
#print axioms AlgebraicGeometry.Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.orderAt_genericPullback
#print axioms AlgebraicGeometry.ratCartierPullback_eq_regularPullback
#print axioms AlgebraicGeometry.ratCartierPullback_apply_of_isRegular
#print axioms AlgebraicGeometry.roundUp_ratCartierPullback_of_isRegular
-- (`library/SchemeTheory/Divisors/RegularPullback/Defs.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.regularPullback
-- (`library/SchemeTheory/Divisors/StrictNormalCrossings/Component.lean`):
#print axioms AlgebraicGeometry.exists_isWeaklyRegular_ofList_eq_stalk_vanishingIdeal_closure_sup
-- (`library/SchemeTheory/Divisors/StrictNormalCrossings/Defs.lean`):
#print axioms AlgebraicGeometry.HasStrictNormalCrossingsSupport
-- (`library/SchemeTheory/Divisors/StrictNormalCrossings/RegularPullback.lean`):
#print axioms AlgebraicGeometry.preimage_closure_singleton_of_flat
#print axioms AlgebraicGeometry.pairwiseDisjoint_closure_singleton_of_isRegular
#print axioms AlgebraicGeometry.comap_vanishingIdeal_of_isReduced_subscheme
#print axioms AlgebraicGeometry.comap_vanishingIdeal_of_isRegular_subscheme
#print axioms AlgebraicGeometry.comap_vanishingIdeal_closure_and_pairwiseDisjoint
#print axioms AlgebraicGeometry.eq_of_mem_preimage_closure
#print axioms AlgebraicGeometry.HasStrictNormalCrossingsSupport.preimage
#print axioms AlgebraicGeometry.HasStrictNormalCrossingsSupport.preimage_of_smooth
-- (`library/SchemeTheory/Divisors/WeilDivisor/Defs.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.toRat
#print axioms AlgebraicGeometry.AlgebraicCycle.roundUp
#print axioms AlgebraicGeometry.AlgebraicCycle.roundDown
#print axioms AlgebraicGeometry.AlgebraicCycle.closedSupport
#print axioms AlgebraicGeometry.principalCycle
#print axioms AlgebraicGeometry.IsDivisorSection
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Defs.lean`):
#print axioms DCAG.Duality.pushforwardQCoh
#print axioms DCAG.Duality.pullbackQCoh
#print axioms DCAG.Duality.properShriek
#print axioms DCAG.Duality.pushforwardQCohComp
#print axioms DCAG.Duality.baseChangeQCoh
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/RegularShiftedInvertible.lean`):
#print axioms DCAG.Duality.IsDualizingComplex.restrictFunctor
#print axioms DCAG.Duality.IsDualizingComplex.exists_isInvertible_iso_singleFunctor
#print axioms DCAG.Duality.IsDualizingComplex.exists_isInvertible_iso_shift_restrict
#print axioms DCAG.Duality.exists_isInvertible_iso_shift_restrict_upperShriek
-- (`library/SchemeTheory/MorphismsOfSchemes/Fiber/Proper.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.isProper_fiberToSpecResidueField
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/Basic.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_isoOpen
#print axioms AlgebraicGeometry.Scheme.Hom.mem_exceptionalLocus_iff
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.isoOpen
#print axioms AlgebraicGeometry.Scheme.Hom.IsExceptionalPoint
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/LocalSubring.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.localSubring
#print axioms AlgebraicGeometry.Scheme.Hom.mem_localSubring_iff
#print axioms AlgebraicGeometry.Scheme.Hom.localSubring_comp
#print axioms AlgebraicGeometry.Scheme.Hom.localSubring_comp_of_isIso_stalkMap
#print axioms AlgebraicGeometry.Scheme.Hom.functionFieldEquiv
#print axioms AlgebraicGeometry.Scheme.Hom.stalkToFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.dominantFunctionFieldMap_stalkToFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.injective_stalkToFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.range_stalkToFunctionField
#print axioms AlgebraicGeometry.Scheme.Hom.stalkEquivLocalSubring
#print axioms AlgebraicGeometry.Scheme.Hom.coe_stalkEquivLocalSubring
#print axioms AlgebraicGeometry.Scheme.Hom.isFractionRing_localSubring
#print axioms AlgebraicGeometry.Scheme.Hom.specMap_stalkToFunctionField_comp
#print axioms AlgebraicGeometry.Scheme.Hom.apply_eq_apply_of_localSubring_eq
#print axioms AlgebraicGeometry.Scheme.Hom.localSubring_injective
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/NormalModel/Defs.lean`):
#print axioms AlgebraicGeometry.isNormalModel
#print axioms AlgebraicGeometry.NormalModel
#print axioms AlgebraicGeometry.NormalModel.scheme
#print axioms AlgebraicGeometry.NormalModel.ρ
#print axioms AlgebraicGeometry.NormalModel.Hom.scheme
#print axioms AlgebraicGeometry.NormalModel.center
#print axioms AlgebraicGeometry.NormalModel.IsExceptionalOverBase
#print axioms AlgebraicGeometry.NormalModel.localSubring
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform
-- (`library/SchemeTheory/MorphismsOfSchemes/Regular.lean`):
#print axioms AlgebraicGeometry.IsGeometricallyRegularAt.isRegularLocalRing_stalk
#print axioms AlgebraicGeometry.ringKrullDim_stalk_eq_add_of_flat
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.flat
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.isRegularLocalRing_stalk_quotient
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.isRegularLocalRing_stalk
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.isRegular_source
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.of_isPullback
#print axioms AlgebraicGeometry.isRegular_specMap_iff
-- (`library/SchemeTheory/MorphismsOfSchemes/RegularCodimensionOne.lean`):
#print axioms AlgebraicGeometry.coheight_fiberι_of_flat
#print axioms AlgebraicGeometry.coheight_apply_le_of_flat
#print axioms AlgebraicGeometry.mem_genericPoints_iff_coheight_eq_zero
#print axioms AlgebraicGeometry.coheight_eq_one_of_mem_genericPoints_fiber
#print axioms AlgebraicGeometry.exists_coheight_eq_one_and_apply_eq
#print axioms AlgebraicGeometry.mem_genericPoints_of_isClosedImmersion
#print axioms AlgebraicGeometry.finite_setOf_coheight_eq_one_and_mem
#print axioms AlgebraicGeometry.finite_setOf_coheight_eq_one_and_apply_mem
#print axioms AlgebraicGeometry.exists_mem_nhds_finite_inter_setOf_coheight_eq_one
#print axioms AlgebraicGeometry.Scheme.Hom.isUnit_stalkMap_of_coheight_eq_zero
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.coheight_eq_one_or_eq_zero
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.irreducible_stalkMap
-- (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/SiteObjectOfFiniteType.lean`):
#print axioms AlgebraicGeometry.Space.exists_siteObject_iso_of_isProper
#print axioms AlgebraicGeometry.Space.exists_siteObject_iso_of_etale
-- The sheaf of a Weil divisor, [Lan26m] Definition 9.2 (1) and Remark 9.5 (1)
-- (`library/SchemeTheory/Divisors/DivisorSheaf/`)
#print axioms AlgebraicGeometry.Scheme.genericPointStalkModuleSectionsIso_hom
#print axioms AlgebraicGeometry.Scheme.bijective_genericPointStalkModuleValue
#print axioms AlgebraicGeometry.Scheme.genericPointStalkModuleValue_smul
#print axioms AlgebraicGeometry.Scheme.genericPointStalkModuleValue_map
#print axioms AlgebraicGeometry.Scheme.genericValues_apply_of_mem
#print axioms AlgebraicGeometry.Scheme.genericValues_apply_of_notMem
#print axioms AlgebraicGeometry.Scheme.genericValues_smul
#print axioms AlgebraicGeometry.Scheme.genericValues_map
#print axioms AlgebraicGeometry.Scheme.existsUnique_genericValues_eq
#print axioms AlgebraicGeometry.mem_divisorSections_iff
#print axioms AlgebraicGeometry.map_mem_divisorSections_iff
#print axioms AlgebraicGeometry.existsUnique_germ_eq_of_mem_divisorSections
#print axioms AlgebraicGeometry.divisorSubsheaf_obj
#print axioms AlgebraicGeometry.Scheme.exists_orderAt_eq
#print axioms AlgebraicGeometry.exists_opens_forall_apply_eq_zero
#print axioms AlgebraicGeometry.isLocalEquation_one_toRat_iff
#print axioms AlgebraicGeometry.isRatCartier_iff_exists_isLocallyPrincipal
#print axioms AlgebraicGeometry.isDivisorSection_divisorSheafValues
#print axioms AlgebraicGeometry.divisorSheafValues_apply_of_notMem
#print axioms AlgebraicGeometry.divisorSheafValues_smul
#print axioms AlgebraicGeometry.divisorSheafValues_map
#print axioms AlgebraicGeometry.divisorSheaf_section_ext
#print axioms AlgebraicGeometry.exists_divisorSheafValues_eq
#print axioms AlgebraicGeometry.Scheme.Modules.isInvertibleModule_iff_exists_bijective_smul
#print axioms AlgebraicGeometry.IsLocalEquation.exists_bijective_smul
#print axioms AlgebraicGeometry.divisorSheafValues_ne_zero_of_bijective_smul
#print axioms AlgebraicGeometry.orderAt_divisorSheafValues_of_bijective_smul
#print axioms AlgebraicGeometry.exists_isLocalEquation_of_bijective_smul
#print axioms AlgebraicGeometry.isInvertibleModule_divisorSheaf_iff
#print axioms AlgebraicGeometry.nonempty_iso_divisorSheaf
#print axioms AlgebraicGeometry.germ_mul_eq_of_divisorSheafValues_mul_eq_one
#print axioms AlgebraicGeometry.IsLocalEquation.mul
#print axioms AlgebraicGeometry.nonempty_tensor_divisorSheaf_iso
#print axioms AlgebraicGeometry.AlgebraicCycle.IsLocallyPrincipal.of_eq_ratCartierPullback
#print axioms AlgebraicGeometry.nonempty_pullback_divisorSheaf_iso
-- (`library/SchemeTheory/Divisors/DivisorIdeal/Basic.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.finite_support_inter_of_isCompact
#print axioms AlgebraicGeometry.mem_ideal_divisorIdeal_iff
#print axioms AlgebraicGeometry.Scheme.exists_genericFunctions_germ_eq
#print axioms AlgebraicGeometry.Scheme.mem_maximalIdeal_pow_iff_le_orderAt
#print axioms AlgebraicGeometry.mem_ideal_divisorIdeal_iff_isDivisorSection
#print axioms AlgebraicGeometry.IsLocalEquation.ideal_divisorIdeal_eq_span
#print axioms AlgebraicGeometry.isEffectiveCartierDivisor_divisorIdeal
#print axioms AlgebraicGeometry.exists_idealSheafSection_eq_iff_isDivisorSection
#print axioms AlgebraicGeometry.nonempty_idealSheafOfModules_divisorIdeal_iso
-- (`library/SchemeTheory/Divisors/DivisorIdeal/Defs.lean`):
#print axioms AlgebraicGeometry.divisorIdeal
-- (`library/SchemeTheory/Divisors/DivisorIdeal/Regular.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.isLocallyPrincipal_of_isRegular
#print axioms AlgebraicGeometry.isEffectiveCartierDivisor_divisorIdeal_neg_roundUp
-- (`library/SchemeTheory/Divisors/DivisorSheaf/UnitSection.lean`):
#print axioms AlgebraicGeometry.exists_divisorSheafValues_eq_one
#print axioms AlgebraicGeometry.exists_smul_germ_eq_of_forall_surjective_smul
#print axioms AlgebraicGeometry.mem_nonvanishingLocus_divisorSheaf_iff
-- (`library/SchemeTheory/Divisors/RatAmple/Basic.lean`):
#print axioms AlgebraicGeometry.invertibleCurveDegree_pullback_eq_intersectionNumber
#print axioms AlgebraicGeometry.invertibleCurveDegree_divisorSheaf_neg
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RatAmple/SupportInFiber.lean`):
#print axioms AlgebraicGeometry.invertibleCurveDegree_pullback_divisorSheaf_pos
#print axioms AlgebraicGeometry.exists_curve_inter_nonempty_not_subset
#print axioms AlgebraicGeometry.exists_curve_fiber_of_closedSupport_ne
-- (`library/SchemeTheory/Divisors/RatCartier/Support.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.germ_app_eq_genericPullback
#print axioms AlgebraicGeometry.IsLocalEquation.exists_section
#print axioms AlgebraicGeometry.IsLocalEquation.isUnit_germ_iff
#print axioms AlgebraicGeometry.closedSupport_ratCartierPullback
-- (`Scheme/DerivedCategoriesOfSchemes/Birational/ConnectedFibers.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.isIso_fiberToSpecResidueField_of_isIso_morphismRestrict
#print axioms AlgebraicGeometry.IsBirational.isIntegral
#print axioms AlgebraicGeometry.IsBirational.connectedSpace_fiber
-- (`Scheme/DerivedCategoriesOfSchemes/Birational/DirectImage.lean`):
#print axioms AlgebraicGeometry.IsBirational.bijective_appTop
#print axioms AlgebraicGeometry.IsBirational.isIso_app_of_isAffineOpen
#print axioms AlgebraicGeometry.IsBirational.isIso_app
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/NormalModel/DivisorPushforward.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.surjective_genericPullback_of_isBirational
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_comp_apply
#print axioms AlgebraicGeometry.Scheme.orderAt_genericPullback_eq_zero
#print axioms AlgebraicGeometry.NormalModel.strictTransformCycle_eq_birationalTransform
#print axioms AlgebraicGeometry.NormalModel.toSelf
#print axioms AlgebraicGeometry.NormalModel.strictTransformCycle_ρ_eq_birationalTransform
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_apply_eq_strictTransform
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_principalCycle_genericPullback
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_principalCycle
#print axioms AlgebraicGeometry.NormalModel.eq_zero_of_isRatLinearlyEquivalent_zero
-- (`library/SchemeTheory/Varieties/CurveThroughPoint.lean`):
#print axioms IsLocalRing.exists_prime_notMem_forall_eq_maximalIdeal
#print axioms AlgebraicGeometry.Scheme.exists_isImmediateSpecialization_notMem
#print axioms AlgebraicGeometry.Scheme.topologicalKrullDim_vanishingIdeal_closure_singleton
#print axioms AlgebraicGeometry.Scheme.exists_integral_curve_not_subset
-- (`library/SchemeTheory/PropertiesOfSchemes/NormalComponents.lean`):
#print axioms AlgebraicGeometry.Scheme.isOpen_connectedComponent
#print axioms AlgebraicGeometry.Scheme.isIntegral_of_eq_connectedComponent
#print axioms AlgebraicGeometry.Scheme.closure_eq_connectedComponent
#print axioms AlgebraicGeometry.Scheme.bijOn_connectedComponents_genericPoints
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/Basic.lean`):
#print axioms AlgebraicGeometry.Scheme.isField_stalk_spec_of_isArtinianRing
#print axioms AlgebraicGeometry.Scheme.isNormal_spec_of_isArtinianRing
#print axioms AlgebraicGeometry.Scheme.finite_irreducibleComponents_spec
#print axioms AlgebraicGeometry.Scheme.isFinite_fromNormalizationIn
#print axioms AlgebraicGeometry.Scheme.surjective_fromNormalizationIn
#print axioms AlgebraicGeometry.Scheme.isNormal_normalizationIn
#print axioms AlgebraicGeometry.Scheme.isExcellentScheme_normalizationIn
#print axioms AlgebraicGeometry.Scheme.isNoetherian_normalizationIn
#print axioms AlgebraicGeometry.Scheme.image_closure_fromNormalizationIn
#print axioms AlgebraicGeometry.Scheme.isIntegral_connectedComponent_normalizationIn
#print axioms AlgebraicGeometry.Scheme.isFinite_and_surjective_fromNormalizationIn
#print axioms
  AlgebraicGeometry.Scheme.isNormal_and_isExcellentScheme_and_isNoetherian_normalizationIn
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField
#print axioms AlgebraicGeometry.Scheme.normalizationIn
#print axioms AlgebraicGeometry.Scheme.fromNormalizationIn
#print axioms AlgebraicGeometry.Scheme.toNormalizationIn
#print axioms AlgebraicGeometry.Scheme.Hom.functionFieldPullback
#print axioms AlgebraicGeometry.Scheme.fromSpecGenericFunctions
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/FunctionField.lean`):
#print axioms AlgebraicGeometry.Scheme.exists_section_of_isIntegralElem
#print axioms AlgebraicGeometry.Scheme.isReduced_genericFunctions
#print axioms AlgebraicGeometry.Scheme.SpecMap_eval_fromSpecGenericFunctions
#print axioms AlgebraicGeometry.Scheme.fromSpecGenericFunctions_comp
#print axioms AlgebraicGeometry.Scheme.isDominant_fromSpecGenericFunctions
#print axioms AlgebraicGeometry.Scheme.fromSpecGenericFunctions_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.isIso_app_normalizationDesc
#print axioms AlgebraicGeometry.Scheme.exists_iso_normalizationIn
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/GenericFibre.lean`):
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField_eq
#print axioms integralClosure.isLocalization_of_isIntegral
#print axioms AlgebraicGeometry.Scheme.Hom.isPreimmersion_and_flat_toNormalization
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField_apply
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField_preimage
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField_app
#print axioms AlgebraicGeometry.Scheme.isLocalization_integralClosure
#print axioms AlgebraicGeometry.Scheme.isArtinianRing_of_finite
#print axioms AlgebraicGeometry.Scheme.isPreimmersion_and_flat_toNormalizationIn
#print axioms AlgebraicGeometry.Scheme.isIso_stalkMap_toNormalizationIn
#print axioms AlgebraicGeometry.Scheme.bijOn_toNormalizationIn
-- (`library/SchemeTheory/Divisors/DivisorFunctions/Basic.lean`):
#print axioms AlgebraicGeometry.Scheme.ord_algebraMap_stalk_nonneg
#print axioms AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg
#print axioms AlgebraicGeometry.Scheme.ord_algebraMap_stalk_pos
#print axioms AlgebraicGeometry.Scheme.exists_mem_basicOpen_forall_le_ord
#print axioms AlgebraicGeometry.Scheme.ord_smul
#print axioms AlgebraicGeometry.Scheme.exists_ord_eq
#print axioms AlgebraicGeometry.Scheme.ord_eq_zero_of_mem_basicOpen
#print axioms AlgebraicGeometry.Scheme.mem_one_iff_forall_ord_nonneg
#print axioms AlgebraicGeometry.mem_divisorFunctions_iff
#print axioms AlgebraicGeometry.genericFunctionsEquiv_mem_divisorFunctions_iff
#print axioms AlgebraicGeometry.divisorSheafSectionsEquiv
#print axioms AlgebraicGeometry.coe_divisorSheafSectionsEquiv
#print axioms AlgebraicGeometry.divisorFunctions_ne_bot_and_fg
#print axioms AlgebraicGeometry.exists_mem_basicOpen_smul_mem_divisorFunctions
#print axioms AlgebraicGeometry.exists_mem_divisorFunctions_ord_eq
#print axioms AlgebraicGeometry.mem_span_stalk_divisorFunctions_iff
#print axioms AlgebraicGeometry.divisorFunctions_eq_one_div
-- (`library/SchemeTheory/Divisors/DivisorFunctions/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.instNonemptyTopOpens
#print axioms AlgebraicGeometry.divisorFunctions
-- (`library/SchemeTheory/Divisors/DivisorFunctions/RegularBaseChange.lean`):
#print axioms AlgebraicGeometry.functionFieldMap_genericFunctionsEquiv
#print axioms AlgebraicGeometry.functionFieldMap_germToFunctionField
#print axioms AlgebraicGeometry.ord_functionFieldMap
#print axioms AlgebraicGeometry.le_ord_functionFieldMap_and_exists_eq
#print axioms AlgebraicGeometry.span_image_divisorFunctions_eq
-- (`library/SchemeTheory/Divisors/DivisorSheaf/RoundUp.lean`):
#print axioms AlgebraicGeometry.IsBirational.bijective_genericPullback
#print axioms AlgebraicGeometry.Scheme.Hom.apply_componentGenericPoint
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_componentGenericPoint_eq_zero_iff
#print axioms AlgebraicGeometry.Scheme.orderAt_genericPullback_nonneg
#print axioms AlgebraicGeometry.orderAt_genericPullback_add_ratCartierPullback_nonneg
#print axioms AlgebraicGeometry.isDivisorSection_roundUp_iff
#print axioms AlgebraicGeometry.existsUnique_divisorSheafValues_eq_genericPullback
#print axioms AlgebraicGeometry.existsUnique_divisorSheaf_iso_pushforward_roundUp
-- (`library/SchemeTheory/Divisors/RelativelyNef/Basic.lean`):
#print axioms AlgebraicGeometry.isRelativelyNef_iff
#print axioms AlgebraicGeometry.exists_toRat_eq_ratCartierPullback
#print axioms AlgebraicGeometry.IsRatCartier.exists_pullback_divisorSheaf_iso
#print axioms AlgebraicGeometry.IsRelativelyNef.ratCartierPullback_comp
#print axioms AlgebraicGeometry.isRelativelyNef_ratCartierPullback
#print axioms AlgebraicGeometry.IsRelativelyNef.ratCartierPullback
-- (`library/SchemeTheory/Divisors/RelativelyNef/Defs.lean`):
#print axioms AlgebraicGeometry.IsRelativelyNef
-- (`library/SchemeTheory/MorphismsOfSchemes/MaximallyDominating.lean`):
#print axioms AlgebraicGeometry.IsMaximallyDominating
#print axioms AlgebraicGeometry.isMaximallyDominating_of_flat
#print axioms AlgebraicGeometry.IsBirational.isMaximallyDominating
-- (`library/SchemeTheory/Varieties/CurveDegreeImage.lean`):
#print axioms AlgebraicGeometry.invertibleCurveDegree_pullback_nonneg
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Dualizing.lean`):
#print axioms DCAG.Duality.isDualizingComplex_properShriek
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/Birational.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.isIso_normalizationMap_morphismRestrict
#print axioms AlgebraicGeometry.Scheme.existsUnique_normalizationIn_hom
#print axioms AlgebraicGeometry.Scheme.exists_isIntegral_and_bijective_dominantFunctionFieldMap
#print axioms AlgebraicGeometry.Scheme.isProper_and_isBirational_of_comp_fromNormalizationIn
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/Dominant.lean`):
#print axioms AlgebraicGeometry.Scheme.exists_iso_normalizationIn_of_iso
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField_injective
#print axioms AlgebraicGeometry.Scheme.specOfFunctionField_comp
#print axioms AlgebraicGeometry.Scheme.exists_iso_normalizationIn_dominantFunctionFieldMap
#print axioms AlgebraicGeometry.Scheme.exists_iso_normalizationIn_connectedComponent
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/Dualizing.lean`):
#print axioms AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_of_isProper
#print axioms AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_fromNormalizationIn
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/GenericFibre.lean`):
#print axioms AlgebraicGeometry.Scheme.fromNormalizationIn_toNormalizationIn_apply
-- (`library/SchemeTheory/Divisors/RelativelyNef/Ample.lean`):
#print axioms AlgebraicGeometry.IsRelativelyNef.add
#print axioms AlgebraicGeometry.IsRatAmple.isRelativelyNef
-- (`library/SchemeTheory/Divisors/RelativelyBig/Basic.lean`):
#print axioms AlgebraicGeometry.finrank_globalSections_of_iso_unit
#print axioms AlgebraicGeometry.isBigOverField_of_isIso
#print axioms AlgebraicGeometry.IsBigOverField.isFinite_of_finrank_eq_one
-- (`library/SchemeTheory/Divisors/RelativelyBig/Birational.lean`):
#print axioms AlgebraicGeometry.IsBirational.isIso_fiberToSpecResidueField
#print axioms AlgebraicGeometry.IsBirational.isRelativelyBig
-- (`library/SchemeTheory/Divisors/RelativelyBig/Defs.lean`):
#print axioms AlgebraicGeometry.IsRelativelyBig
-- (`Scheme/CanonicalDivisors/RelativelyNef/SupportInFiber.lean`):
#print axioms AlgebraicGeometry.closedSupport_eq_preimage_of_isRelativelyNef_neg
-- (`library/SchemeTheory/Divisors/RatLinearEquivalence/Basic.lean`):
#print axioms AlgebraicGeometry.isRatLinearlyEquivalent_iff
#print axioms AlgebraicGeometry.IsRatLinearlyEquivalent.refl
#print axioms AlgebraicGeometry.IsRatLinearlyEquivalent.symm
#print axioms AlgebraicGeometry.IsRatLinearlyEquivalent.trans
#print axioms AlgebraicGeometry.isRatLinearlyEquivalent_equivalence
#print axioms AlgebraicGeometry.IsRatLinearlyEquivalent.ratCartierPullback
#print axioms AlgebraicGeometry.IsRatCartier.isRatLinearlyEquivalent_zero_of_forall_specializes
#print axioms AlgebraicGeometry.IsRatCartier.isRatLinearlyEquivalent_zero
#print axioms AlgebraicGeometry.IsRatCartier.isRatLinearlyEquivalent_ratCartierPullback_zero
-- (`library/SchemeTheory/Divisors/RatLinearEquivalence/Defs.lean`):
#print axioms AlgebraicGeometry.IsRatLinearlyEquivalent
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/NormalModel/Basic.lean`):
#print axioms AlgebraicGeometry.NormalModel.isBirational
#print axioms AlgebraicGeometry.NormalModel.Hom.scheme_ρ
#print axioms AlgebraicGeometry.NormalModel.coe_center
#print axioms AlgebraicGeometry.NormalModel.isNormalModel_id
#print axioms AlgebraicGeometry.NormalModel.self
#print axioms AlgebraicGeometry.NormalModel.isBirational_scheme
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.symm
#print axioms AlgebraicGeometry.NormalModel.localSubring_injective
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.unique
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.unique'
-- (`library/SchemeTheory/Divisors/BirationalTransform/Basic.lean`):
#print axioms AlgebraicGeometry.NormalModel.not_isExceptionalOverBase_iff
#print axioms AlgebraicGeometry.NormalModel.isDiscreteValuationRing_and_isFractionRing_localSubring
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.center_eq
#print axioms AlgebraicGeometry.NormalModel.isBirationalTransform_strictTransform
#print axioms AlgebraicGeometry.NormalModel.isBirationalTransform_iff_eq_strictTransform
#print axioms AlgebraicGeometry.NormalModel.exists_isBirationalTransform_iff
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_apply
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_apply_eq_zero
-- (`library/SchemeTheory/Divisors/BirationalTransform/Defs.lean`):
#print axioms AlgebraicGeometry.NormalModel.birationalTransform
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/StrictTransform/Basic.lean`):
#print axioms AlgebraicGeometry.apply_strictTransform_mem_isoOpen
#print axioms AlgebraicGeometry.apply_strictTransform
#print axioms AlgebraicGeometry.coheight_strictTransform
#print axioms AlgebraicGeometry.strictTransformCycle_apply_of_mem
#print axioms AlgebraicGeometry.strictTransformCycle_apply_of_notMem
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/StrictTransform/Defs.lean`):
#print axioms AlgebraicGeometry.strictTransform
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/Domination.lean`):
#print axioms AlgebraicGeometry.exists_isNormal_isBirational_comp_eq
#print axioms AlgebraicGeometry.exists_isNormal_isFinite_isIso_morphismRestrict
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/LocalRing.lean`):
#print axioms AlgebraicGeometry.localRingInFunctionField
#print axioms AlgebraicGeometry.mem_localRingInFunctionField_iff
#print axioms AlgebraicGeometry.mem_localRingInFunctionField_iff_of_specializes
#print axioms AlgebraicGeometry.apply_componentGenericPoint
#print axioms AlgebraicGeometry.apply_eq_of_localRing_eq
#print axioms AlgebraicGeometry.eq_of_localRing_eq
#print axioms AlgebraicGeometry.localRingInFunctionField_comp
#print axioms AlgebraicGeometry.strictTransform_eq_of_localRing_eq
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/NormalCompactification.lean`):
#print axioms AlgebraicGeometry.isBirational_of_isOpenImmersion
#print axioms AlgebraicGeometry.IsBirational.of_isOpenImmersion_comp
#print axioms AlgebraicGeometry.exists_isNormal_isProper_isBirational_comp_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CanonicalDivisor/Basic.lean`):
#print axioms AlgebraicGeometry.divisor_apply_of_isTraceLift
#print axioms AlgebraicGeometry.canonicalDivisor_apply
#print axioms AlgebraicGeometry.canonicalDivisor_strictTransform
#print axioms AlgebraicGeometry.canonicalDivisor_id
#print axioms AlgebraicGeometry.canonicalDivisor_eq_of_iso
#print axioms AlgebraicGeometry.isDualizingComplex_rightAdjoint_obj
#print axioms AlgebraicGeometry.canonicalDivisor_eq_of_adjunction
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CanonicalDivisor/Defs.lean`):
#print axioms AlgebraicGeometry.RationalSection.properShriek
#print axioms AlgebraicGeometry.canonicalDivisor
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CanonicalDivisor/Existence.lean`):
#print axioms AlgebraicGeometry.existsUnique_isTraceLift
#print axioms AlgebraicGeometry.existsUnique_rationalSection_properShriek
-- (`library/SchemeTheory/Divisors/GenericFunctions/CodimensionOne.lean`):
#print axioms AlgebraicGeometry.Scheme.coheight_eq_zero_of_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.coheight_le_one_of_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.componentGenericPoint_coe
#print axioms AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_of_coheight_le_one
-- (`library/SchemeTheory/Divisors/ModuleOrder/Basic.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.eq_zero_of_smul_eq_zero_of_mem_genericPoints
#print axioms AlgebraicGeometry.Scheme.Modules.IsOrderAt.unique
#print axioms AlgebraicGeometry.Scheme.Modules.exists_isOrderAt
#print axioms AlgebraicGeometry.Scheme.Modules.isOrderAt_zero
#print axioms AlgebraicGeometry.Scheme.Modules.IsOrderAt.smul
#print axioms AlgebraicGeometry.Scheme.Modules.IsOrderAt.map
#print axioms AlgebraicGeometry.Scheme.Modules.exists_mem_nhds_finite_not_isOrderAt_zero
-- (`library/SchemeTheory/Divisors/ModuleOrder/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.IsOrderAt
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Basic.lean`):
#print axioms AlgebraicGeometry.RationalSection.isWeilDivisor_divisor
#print axioms AlgebraicGeometry.RationalSection.isOrderAt_divisor
#print axioms AlgebraicGeometry.RationalSection.eq_divisor
#print axioms AlgebraicGeometry.RationalSection.divisor_smul
#print axioms AlgebraicGeometry.RationalSection.exists_eq_smul
#print axioms AlgebraicGeometry.RationalSection.divisor_map
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Defs.lean`):
#print axioms AlgebraicGeometry.RationalSection
#print axioms AlgebraicGeometry.RationalSection.map
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Divisor.lean`):
#print axioms AlgebraicGeometry.RationalSection.divisor
#print axioms AlgebraicGeometry.RationalSection.smul
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Existence.lean`):
#print axioms AlgebraicGeometry.RationalSection.exists_degree
#print axioms AlgebraicGeometry.RationalSection.existsUnique_degree
#print axioms AlgebraicGeometry.RationalSection.nonempty
#print axioms AlgebraicGeometry.RationalSection.nonempty_stalk_iso
#print axioms AlgebraicGeometry.RationalSection.exists_span_singleton_eq_top
#print axioms AlgebraicGeometry.RationalSection.span_val_eq_top
#print axioms AlgebraicGeometry.RationalSection.existsUnique_divisor
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Pullback.lean`):
#print axioms AlgebraicGeometry.RationalSection.pullback
#print axioms AlgebraicGeometry.RationalSection.divisor_pullback_apply
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Transport.lean`):
#print axioms AlgebraicGeometry.RationalSection.exists_eq_smul_specializationMap
#print axioms AlgebraicGeometry.RationalSection.divisor_apply_eq_orderAt
#print axioms AlgebraicGeometry.RationalSection.divisor_apply_eq_divisor_apply
-- (`Scheme/DualityForSchemes/DualizingComplexRegularPoint.lean`):
#print axioms DCAG.Duality.IsDualizingComplex.exists_stalk_homology_iso
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Counit.lean`):
#print axioms DCAG.Duality.isIso_pullbackQCoh_map_counit
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Defs.lean`):
#print axioms DCAG.Duality.adjunctionQCoh
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/Basic.lean`):
#print axioms AlgebraicGeometry.pullbackStalkMap_apply
#print axioms AlgebraicGeometry.pullbackStalkMap_smul
#print axioms AlgebraicGeometry.specializationMap_pullbackStalkMap
#print axioms AlgebraicGeometry.pullbackStalkMap_naturality
#print axioms AlgebraicGeometry.span_pullbackStalkMap_eq_top
#print axioms AlgebraicGeometry.pullbackStalkMap_injective
#print axioms AlgebraicGeometry.isIso_pullbackStalkMap
#print axioms AlgebraicGeometry.isIso_modulesStalkFunctor_map_of_isIso_pullbackQCoh_map
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/Defs.lean`):
#print axioms AlgebraicGeometry.pullbackStalkMap
#print axioms AlgebraicGeometry.pushforwardStalkMap
#print axioms AlgebraicGeometry.IsTraceLift
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/Pushforward.lean`):
#print axioms AlgebraicGeometry.isIso_pushforwardStalkMap
#print axioms AlgebraicGeometry.pushforwardStalkMap_naturality
#print axioms AlgebraicGeometry.specializationMap_pushforwardStalkMap
#print axioms AlgebraicGeometry.isIso_stalk_qcqsTrace
#print axioms AlgebraicGeometry.exists_isTraceLift_iff
-- (`library/SchemeTheory/MorphismsOfSchemes/MaximallyDominating.lean`):
#print axioms AlgebraicGeometry.isDominant_of_isMaximallyDominating
#print axioms AlgebraicGeometry.IsMaximallyDominating.comp
-- (`library/SchemeTheory/MorphismsOfSchemes/RegularNormal.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source
#print axioms AlgebraicGeometry.isNormal_spec_of_isRegularRingHom
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/BaseChange.lean`):
#print axioms AlgebraicGeometry.RationalSection.exists_specializationMap_val
#print axioms AlgebraicGeometry.isDualizingComplex_pullbackQCoh_properShriek
#print axioms AlgebraicGeometry.exists_isTraceLift_pullback
#print axioms AlgebraicGeometry.canonicalDivisor_pullback
#print axioms AlgebraicGeometry.canonicalDivisor_morphismRestrict
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CanonicalDivisor/Choices.lean`):
#print axioms AlgebraicGeometry.canonicalDivisor_map
#print axioms AlgebraicGeometry.canonicalDivisor_shift
#print axioms AlgebraicGeometry.canonicalDivisor_smul
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/Composition.lean`):
#print axioms AlgebraicGeometry.canonicalDivisor_comp
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/RegularBaseChange.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.IsRegular.orderAt_genericPullback_of_ne_zero
#print axioms AlgebraicGeometry.RationalSection.divisor_pullback_apply_eq_orderAt
#print axioms AlgebraicGeometry.RationalSection.divisor_pullback_apply_eq_zero
#print axioms AlgebraicGeometry.RationalSection.divisor_pullback
#print axioms AlgebraicGeometry.regularPullback_canonicalDivisor_strictTransform
#print axioms AlgebraicGeometry.principalCycle_genericPullback_eq_zero
#print axioms AlgebraicGeometry.canonicalDivisor_pullback_eq_regularPullback
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/RegularPullback.lean`):
#print axioms AlgebraicGeometry.IsRatCartier.regularPullback
#print axioms AlgebraicGeometry.logCanonicalDivisor_regularPullback
#print axioms AlgebraicGeometry.IsPair.regularPullback
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/LocalComparison.lean`):
#print axioms AlgebraicGeometry.exists_mem_pullback_eq_smul
#print axioms AlgebraicGeometry.divisor_apply_eq_of_pullback_eq_smul
#print axioms AlgebraicGeometry.canonicalDivisor_apply_eq_of_pullback_eq_smul
#print axioms AlgebraicGeometry.exists_mem_divisor_eq_orderAt_add
#print axioms AlgebraicGeometry.isLocallyPrincipal_divisor_sub_divisor
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/Basic.lean`):
#print axioms AlgebraicGeometry.logCanonicalDivisor_apply
#print axioms AlgebraicGeometry.discrepancy_of_mem_isoOpen
#print axioms AlgebraicGeometry.discrepancy_strictTransform
#print axioms AlgebraicGeometry.isLocalEquation_logCanonicalDivisor
#print axioms AlgebraicGeometry.isRatCartier_logCanonicalDivisor
#print axioms AlgebraicGeometry.discrepancy_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/Defs.lean`):
#print axioms AlgebraicGeometry.logCanonicalDivisor
#print axioms AlgebraicGeometry.discrepancy
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/FiniteType.lean`):
#print axioms AlgebraicGeometry.discrepancy_apply_of_isOpenImmersion
#print axioms AlgebraicGeometry.localRingInFunctionField_apply_of_isOpenImmersion
#print axioms AlgebraicGeometry.discrepancy_eq_of_isOpenImmersion
#print axioms AlgebraicGeometry.exists_isNormal_isProper_discrepancy_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/LocalRing.lean`):
#print axioms AlgebraicGeometry.discrepancy_comp_of_mem_isoOpen
#print axioms AlgebraicGeometry.discrepancy_comp_strictTransform
#print axioms AlgebraicGeometry.discrepancy_eq_of_localRing_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/FiniteType.lean`):
#print axioms AlgebraicGeometry.isExceptionalPoint_iff_two_le_coheight
#print axioms AlgebraicGeometry.isKltPair_iff_of_locallyOfFiniteType
#print axioms AlgebraicGeometry.isCanonicalPair_iff_of_locallyOfFiniteType
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/DimensionOne.lean`):
#print axioms AlgebraicGeometry.IsBirational.isIso_of_topologicalKrullDim_le_one
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CrepantDivisor/Basic.lean`):
#print axioms AlgebraicGeometry.crepantDivisor_apply
#print axioms AlgebraicGeometry.isWeilDivisor_crepantDivisor
#print axioms AlgebraicGeometry.logCanonicalDivisor_crepantDivisor
#print axioms AlgebraicGeometry.isRatCartier_logCanonicalDivisor_crepantDivisor
#print axioms AlgebraicGeometry.discrepancy_comp
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CrepantDivisor/Defs.lean`):
#print axioms AlgebraicGeometry.crepantDivisor
#print axioms AlgebraicGeometry.IsLogResolution.hasStrictNormalCrossingsSupport_crepantDivisor
-- (`Scheme/CanonicalDivisors/Discrepancy/FlatPreimmersion.lean`):
#print axioms AlgebraicGeometry.logCanonicalDivisor_pullback
#print axioms AlgebraicGeometry.isRatCartier_logCanonicalDivisor_pullback
#print axioms AlgebraicGeometry.AlgebraicCycle.exists_forall_apply_eq
#print axioms AlgebraicGeometry.discrepancy_of_isPullback
#print axioms AlgebraicGeometry.discrepancy_eq_sub_ratCartierPullback
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/LocalBase.lean`):
#print axioms AlgebraicGeometry.instIsNormalSpecStalk
#print axioms AlgebraicGeometry.exists_discrepancy_fromSpecStalk_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/DualizingComplexLocalRing.lean`):
#print axioms DCAG.Duality.isDualizingComplex_pullbackQCoh_fromSpecStalk
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/Restrict.lean`):
#print axioms AlgebraicGeometry.discrepancy_morphismRestrict
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/Crepant.lean`):
#print axioms AlgebraicGeometry.isKltPair_of_forall_neg_one_lt_discrepancy
-- (`library/SchemeTheory/Divisors/RatCartier/Composition.lean`):
#print axioms AlgebraicGeometry.ratCartierPullback_comp
-- (`library/SchemeTheory/Divisors/GenericFunctions/Pullback.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_comp
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_congr
#print axioms AlgebraicGeometry.Scheme.Hom.exists_genericPullback_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/Basic.lean`):
#print axioms AlgebraicGeometry.IsKltPair.isPair
#print axioms AlgebraicGeometry.IsCanonicalPair.isPair
#print axioms AlgebraicGeometry.isPair_iff
#print axioms AlgebraicGeometry.isKltPair_iff
#print axioms AlgebraicGeometry.isKltType_iff
#print axioms AlgebraicGeometry.isCanonicalPair_iff
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/Defs.lean`):
#print axioms AlgebraicGeometry.IsPair
#print axioms AlgebraicGeometry.IsKltPair
#print axioms AlgebraicGeometry.IsCanonicalPair
#print axioms AlgebraicGeometry.IsKltType
#print axioms AlgebraicGeometry.IsKltTypeRing
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/DimensionOne.lean`):
#print axioms AlgebraicGeometry.IsKltPair.lt_one
#print axioms AlgebraicGeometry.isKltPair_iff_of_topologicalKrullDim_le_one
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/RationalSection/Shift.lean`):
#print axioms AlgebraicGeometry.RationalSection.shift
#print axioms AlgebraicGeometry.RationalSection.divisor_shift
-- (`Scheme/DualityForSchemes/ProperTrace/BaseChangeCounit.lean`):
#print axioms DCAG.Duality.pullbackQCoh_map_baseChangeQCoh_comp_counit
-- (`Scheme/DualityForSchemes/ProperTrace/CounitComposition.lean`):
#print axioms DCAG.Duality.derivedPullback_map_comp_counit
#print axioms DCAG.Duality.adjunctionQCoh_counit_app_hom
#print axioms DCAG.Duality.pullbackQCoh_map_comp_counit
-- (`Scheme/DualityForSchemes/ProperTrace/DualizingOpenImmersion.lean`):
#print axioms DCAG.Duality.isDualizingComplex_pullbackQCoh_of_isOpenImmersion
-- (`Scheme/DualityForSchemes/ProperTrace/DualizingUniqueness.lean`):
#print axioms DCAG.Duality.isDualizingComplex_shiftQCoh
#print axioms DCAG.Duality.exists_mem_pullbackQCoh_iso_shift
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Shift.lean`):
#print axioms DCAG.Duality.exists_iso_properShriek_shift
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/BaseChange.lean`):
#print axioms AlgebraicGeometry.pullbackStalkMap_congr
#print axioms AlgebraicGeometry.pushforwardStalkMap_baseChangeQCoh
#print axioms AlgebraicGeometry.IsTraceLift.baseChange
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/Composition.lean`):
#print axioms AlgebraicGeometry.pullbackStalkMap_comp
#print axioms AlgebraicGeometry.pushforwardStalkMap_comp
#print axioms AlgebraicGeometry.IsTraceLift.comp
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/Shift.lean`):
#print axioms AlgebraicGeometry.pullbackStalkMap_shift
#print axioms AlgebraicGeometry.adjunctionQCoh_counit_shift
#print axioms AlgebraicGeometry.pushforwardStalkMap_shift
#print axioms AlgebraicGeometry.IsTraceLift.shift
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/LogResolution/Defs.lean`):
#print axioms AlgebraicGeometry.IsLogResolution
-- (`Scheme/DualityForSchemes/DualizingComplexCompleteLocalRing.lean`):
#print axioms AlgebraicGeometry.exists_isDualizingComplex_spec_of_isAdicComplete
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Discrepancy/LocalSubring.lean`):
#print axioms AlgebraicGeometry.localRingInFunctionField_eq_localSubring
#print axioms AlgebraicGeometry.discrepancy_eq_of_localSubring_eq
-- (`library/SchemeTheory/Divisors/GenericFunctions/LocalSubring.lean`):
#print axioms AlgebraicGeometry.Scheme.genericFunctionsEquiv_genericPullback
#print axioms AlgebraicGeometry.Scheme.orderAt_genericPullback_eq_of_localSubring_eq
-- (`Scheme/CanonicalDivisors/NormalModel/CanonicalDivisor.lean`):
#print axioms AlgebraicGeometry.NormalModel.canonicalDivisor_apply_eq_zero
#print axioms AlgebraicGeometry.NormalModel.canonicalDivisor_eq_canonicalDivisor_scheme
#print axioms AlgebraicGeometry.NormalModel.canonicalDivisor_apply_strictTransform
#print axioms AlgebraicGeometry.NormalModel.canonicalDivisor_sub_ratCartierPullback_apply
#print axioms AlgebraicGeometry.NormalModel.pushforward_canonicalDivisor
#print axioms AlgebraicGeometry.NormalModel.exists_hom_hom
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.strictTransform_eq
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.canonicalDivisor_apply_eq
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_canonicalDivisor
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.principalCycle_apply_eq
#print axioms AlgebraicGeometry.NormalModel.birationalTransform_principalCycle_of_forall
#print axioms AlgebraicGeometry.NormalModel.isRatLinearlyEquivalent_birationalTransform
-- (`Scheme/CanonicalDivisors/NormalModel/Discrepancy/Basic.lean`):
#print axioms AlgebraicGeometry.NormalModel.coeff_eq_discrepancy
#print axioms AlgebraicGeometry.NormalModel.discrepancy_strictTransform_eq
#print axioms AlgebraicGeometry.NormalModel.discrepancy_eq_of_localSubring_eq
#print axioms AlgebraicGeometry.NormalModel.IsBirationalTransform.discrepancy_eq_neg
#print axioms AlgebraicGeometry.NormalModel.isKltPair_iff_forall_neg_one_lt_discrepancy
-- (`Scheme/CanonicalDivisors/NormalModel/Discrepancy/Defs.lean`):
#print axioms AlgebraicGeometry.NormalModel.discrepancy
-- (`Scheme/CanonicalDivisors/NormalModel/Discrepancy/Existence.lean`):
#print axioms AlgebraicGeometry.NormalModel.localSubring_scheme_eq
#print axioms AlgebraicGeometry.NormalModel.coeff_eq_of_localSubring_eq
#print axioms AlgebraicGeometry.NormalModel.existsUnique_coeff_eq
-- (`library/SchemeTheory/MorphismsOfSchemes/CyclicCover/Basic.lean`):
#print axioms AlgebraicGeometry.CyclicChart.functionFieldHom_algebraMap
#print axioms AlgebraicGeometry.CyclicChart.natCast_w_ne_zero
#print axioms AlgebraicGeometry.CyclicChart.isReduced_coverRing_and_finite
#print axioms AlgebraicGeometry.CyclicChart.finite_functionFieldHom
#print axioms AlgebraicGeometry.CyclicChart.exists_iso_normalizationIn
#print axioms AlgebraicGeometry.CyclicChart.isFinite_and_surjective_coverHom
#print axioms AlgebraicGeometry.CyclicChart.isNormal_and_isExcellentScheme_cover
#print axioms AlgebraicGeometry.CyclicChart.coverAction_comp_coverHom
#print axioms AlgebraicGeometry.CyclicChart.coverAction_one
#print axioms AlgebraicGeometry.CyclicChart.coverAction_mul
-- (`library/SchemeTheory/MorphismsOfSchemes/CyclicCover/Defs.lean`):
#print axioms AlgebraicGeometry.CyclicChart
#print axioms AlgebraicGeometry.CyclicChart.fractionField
#print axioms AlgebraicGeometry.CyclicChart.coverRing
#print axioms AlgebraicGeometry.CyclicChart.functionFieldHom
#print axioms AlgebraicGeometry.CyclicChart.cover
#print axioms AlgebraicGeometry.CyclicChart.coverHom
#print axioms AlgebraicGeometry.CyclicChart.coverAut
#print axioms AlgebraicGeometry.CyclicChart.coverAction
-- (`library/SchemeTheory/MorphismsOfSchemes/CyclicCover/Invariants.lean`):
#print axioms AlgebraicGeometry.algebraMap_mem_cyclicModule_iff_isDivisorSection
-- (`library/SchemeTheory/Divisors/GenericFunctions/Affine.lean`):
#print axioms AlgebraicGeometry.specGenericFunctionsEquiv
#print axioms AlgebraicGeometry.specGenericFunctionsEquiv_algebraMap
#print axioms AlgebraicGeometry.specGenericFunctionsEquiv_apply_ne_zero
#print axioms AlgebraicGeometry.exists_algebraMap_eq_iff_forall_orderAt_nonneg
#print axioms AlgebraicGeometry.orderAt_specGenericFunctionsEquiv_zpow
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Dualizing.lean`):
#print axioms DCAG.Duality.isDualizingComplex_upperShriek_ftsHomToBase
#print axioms DCAG.Duality.nonempty_upperShriek_iso_pullback_of_etale
#print axioms DCAG.Duality.nonempty_compactificationUpperShriek_comp_iso
#print axioms DCAG.Duality.nonempty_upperShriek_iso_properShriek
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/Finite.lean`):
#print axioms DCAG.Duality.exists_iso_derivedHomSheaf_qcqsTrace
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/DualizingComplexUniqueness.lean`):
#print axioms DCAG.Duality.exists_isInvertibleModule_tensor_iso_of_isDualizingComplex
-- (`library/SchemeTheory/MorphismsOfSchemes/NormalizationIn/Affine.lean`):
#print axioms AlgebraicGeometry.Scheme.exists_iso_normalizationIn_spec
-- (`library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/RegularBaseChange.lean`):
#print axioms Dualizing.finite_homology_derivedExtensionScalars_of_flat
#print axioms Dualizing.IsDualizingComplex.exists_isGE
#print axioms Dualizing.isRegularLocalRing_closedFiber_of_isRegularRingHom
-- (`library/Preliminaries/CommutativeAlgebra/KummerAlgebra/Regular.lean`):
#print axioms KummerAlgebra.map_under_eq_maximalIdeal_of_forall_notMem
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/NormalModel/Basic.lean`):
#print axioms AlgebraicGeometry.NormalModel.instIsProperScheme
#print axioms AlgebraicGeometry.NormalModel.subsingleton_hom
-- (`Scheme/DerivedCategoriesOfSchemes/CohomologyPushforward/Basic.lean`):
#print axioms DCAG.Duality.isIso_cohomologyPushforwardMap_app_of_isGE
#print axioms DCAG.Duality.isIso_cohomologyPushforwardMap_app_of_isAffineHom
#print axioms DCAG.Duality.pushforwardStalkMap_germ
-- (`Scheme/DerivedCategoriesOfSchemes/CohomologyPushforward/Defs.lean`):
#print axioms DCAG.Duality.cohomologyPushforwardMap
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Basic.lean`):
#print axioms AlgebraicGeometry.toRat_divisor_eq_finitePullback_add
#print axioms AlgebraicGeometry.logCanonicalDivisor_finiteBoundary
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Defs.lean`):
#print axioms AlgebraicGeometry.ramificationDivisor
#print axioms AlgebraicGeometry.finiteBoundary
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Discrepancy.lean`):
#print axioms AlgebraicGeometry.discrepancy_finiteBoundary_add_one
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Finite.lean`):
#print axioms AlgebraicGeometry.finite_setOf_ramificationIndex_ne_one
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Square.lean`):
#print axioms AlgebraicGeometry.ramificationIndex_strictTransform
#print axioms AlgebraicGeometry.exists_divisor_eq_principalCycle_add
#print axioms AlgebraicGeometry.ratCartierPullback_apply_of_comp_eq
-- (`library/SchemeTheory/Divisors/Ramification/Different.lean`):
#print axioms AlgebraicGeometry.exists_forall_trace_preimageGerms_eq
-- (`library/SchemeTheory/Divisors/Ramification/GenericFibre.lean`):
#print axioms AlgebraicGeometry.preimageGerms
#print axioms AlgebraicGeometry.isLocalization_preimageGerms
#print axioms AlgebraicGeometry.finite_functionFieldPullback
-- (`library/SchemeTheory/Divisors/Ramification/GenericStalks.lean`):
#print axioms AlgebraicGeometry.exists_app_smul_eq_zero
#print axioms AlgebraicGeometry.exists_app_smul_eq_germ
-- (`Scheme/CanonicalDivisors/RationalSection/Neighbourhood.lean`):
#print axioms AlgebraicGeometry.RationalSection.exists_isAffineOpen_isGE_bijective_smul
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/CohomologyTrace/Basic.lean`):
#print axioms DCAG.Duality.bijective_pushforward_map_comp_cohomologyTrace
#print axioms DCAG.Duality.eq_zero_of_forall_cohomologyTrace_smul_eq_zero
#print axioms DCAG.Duality.exists_cohomologyTrace_smul_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/CohomologyTrace/Defs.lean`):
#print axioms DCAG.Duality.cohomologyTrace
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/FieldTrace/Basic.lean`):
#print axioms AlgebraicGeometry.bijective_isTraceFamily
#print axioms AlgebraicGeometry.existsUnique_smul_of_isTraceFamily_trace
#print axioms AlgebraicGeometry.existsUnique_isFieldTraceSection
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/FieldTrace/Defs.lean`):
#print axioms AlgebraicGeometry.IsFieldTraceSection
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/FieldTrace/Divisor.lean`):
#print axioms AlgebraicGeometry.divisor_apply_of_isFieldTraceSection
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/GenericTrace/Basic.lean`):
#print axioms AlgebraicGeometry.genericTrace
#print axioms AlgebraicGeometry.isTraceFamily_iff
#print axioms AlgebraicGeometry.eq_zero_of_forall_genericTrace_smul_eq_zero
#print axioms AlgebraicGeometry.exists_forall_genericTrace_smul_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/GenericTrace/Defs.lean`):
#print axioms AlgebraicGeometry.IsTraceFamily
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/GenericPoint.lean`):
#print axioms AlgebraicGeometry.genericPushforwardStalkMap
#print axioms AlgebraicGeometry.existsUnique_genericPushforwardStalkMap_eq
-- (`library/SchemeTheory/Schemes/Modules/StalkSpecialization/Neighbourhood.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.exists_opens_subsingleton_stalk
#print axioms AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_bijective_smul
-- (`library/SchemeTheory/PropertiesOfSchemes/ExcellentOverRat/CharZero.lean`):
#print axioms AlgebraicGeometry.IsExcellentOverRat.charZero_stalk
#print axioms AlgebraicGeometry.IsExcellentOverRat.charZero_residueField
-- (`library/Preliminaries/CommutativeAlgebra/DiscreteValuationRing/Different.lean`):
#print axioms addVal_add_one_eq_ramificationIdx_of_trace
-- (`library/Preliminaries/CommutativeAlgebra/DiscreteValuationRing/DifferentLocalization.lean`):
#print axioms exists_forall_trace_eq_and_addVal_add_one_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Basic.lean`):
#print axioms AlgebraicGeometry.ramificationDivisor_apply
#print axioms AlgebraicGeometry.isWeilDivisor_ramificationDivisor
#print axioms AlgebraicGeometry.finiteBoundary_apply
#print axioms AlgebraicGeometry.isWeilDivisor_finiteBoundary
#print axioms AlgebraicGeometry.isRatCartier_logCanonicalDivisor_finiteBoundary
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Discrepancy.lean`):
#print axioms AlgebraicGeometry.canonicalDivisor_apply_of_isFieldTraceSection
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Hurwitz/Square.lean`):
#print axioms AlgebraicGeometry.isMaximallyDominating_of_comp_eq
#print axioms AlgebraicGeometry.apply_apply_strictTransform
-- (`library/SchemeTheory/Divisors/Ramification/Different.lean`):
#print axioms AlgebraicGeometry.orderAt_eq_of_addVal_eq
#print axioms AlgebraicGeometry.orderAt_add_one_eq_of_addVal_add_one_eq
#print axioms AlgebraicGeometry.functionFieldPullback_genericFunctionsEquiv
#print axioms AlgebraicGeometry.isTorsionFree_preimage
-- (`library/SchemeTheory/Divisors/Ramification/GenericFibre.lean`):
#print axioms AlgebraicGeometry.preimageGerms_apply
#print axioms AlgebraicGeometry.preimageGerms_app
#print axioms AlgebraicGeometry.preimageGerms_injective
-- (`library/SchemeTheory/Divisors/Ramification/GenericStalks.lean`):
#print axioms AlgebraicGeometry.apply_specializes_genericPoint
#print axioms AlgebraicGeometry.genericPoints_mem_preimage
#print axioms AlgebraicGeometry.germ_genericPoint_ne_zero
#print axioms AlgebraicGeometry.functionFieldPullback_germ
#print axioms AlgebraicGeometry.exists_ne_zero_app_mem
#print axioms AlgebraicGeometry.exists_germ_ne_zero_and_forall_eq_zero
#print axioms AlgebraicGeometry.exists_app_mul_eq_germ
-- (`Scheme/CanonicalDivisors/RationalSection/Neighbourhood.lean`):
#print axioms AlgebraicGeometry.exists_opens_forall_isGE
#print axioms AlgebraicGeometry.RationalSection.subsingleton_stalk_of_ne_degree
-- (`library/SchemeTheory/Divisors/RelativelyBig/Basic.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.isGenericallyFinite_of_isIso
#print axioms AlgebraicGeometry.isIso_projectiveSpaceOfModuleToSpec
#print axioms AlgebraicGeometry.Scheme.Hom.IsGenericallyFinite.isFinite
-- (`library/SchemeTheory/Divisors/RelativelyBig/Birational.lean`):
#print axioms AlgebraicGeometry.IsBirational.isRelativelyBigModule
-- (`library/SchemeTheory/Divisors/RelativelyBig/Defs.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.IsGenericallyFinite
#print axioms AlgebraicGeometry.IsBigOverField
#print axioms AlgebraicGeometry.IsRelativelyBigModule
-- (`library/SchemeTheory/Divisors/WeilDivisor/Basic.lean`):
#print axioms AlgebraicGeometry.AlgebraicCycle.finite_support
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/CohomologyTrace/Basic.lean`):
#print axioms DCAG.Duality.cohomologyTrace_naturality
#print axioms DCAG.Duality.isLE_derivedPushforward_of_isAffineHom
#print axioms DCAG.Duality.isGE_properShriek_of_isAffineHom
#print axioms DCAG.Duality.restrictUnit
#print axioms DCAG.Duality.isIso_restrictV_map_properShriek_map_restrictUnit
#print axioms DCAG.Duality.isIso_restrictFunctor_map_homologyFunctor_map
#print axioms DCAG.Duality.bijective_app_homologyFunctor_map_properShriek_map_restrictUnit
#print axioms DCAG.Duality.bijective_app_homologyFunctor_map_restrictUnit
#print axioms DCAG.Duality.isIso_unit_cohomologySheaf_pushforward
#print axioms DCAG.Duality.isIso_unit_cohomologySheaf_properShriek
#print axioms DCAG.Duality.trace_app_restrictUnit
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/FieldTrace/Basic.lean`):
#print axioms AlgebraicGeometry.eq_zero_of_forall_genericTrace_smul_eq_zero_of_isDualizingComplex
#print axioms AlgebraicGeometry.existsUnique_isTraceFamily
#print axioms AlgebraicGeometry.existsUnique_linearMap_isTraceFamily
#print axioms AlgebraicGeometry.degree_properShriek_eq
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/FieldTrace/Divisor.lean`):
#print axioms AlgebraicGeometry.exists_linearMap_app_smul_eq
#print axioms AlgebraicGeometry.exists_forall_eq_mul_of_span_germ_eq_top
#print axioms AlgebraicGeometry.eq_of_forall_genericTrace_preimageGerms_smul_eq
#print axioms AlgebraicGeometry.preimageGerms_smul_eq_of_trace
#print axioms AlgebraicGeometry.exists_smul_germ_eq_val
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/GenericTrace/Basic.lean`):
#print axioms AlgebraicGeometry.genericCohomologyPushforwardStalkEquiv
#print axioms AlgebraicGeometry.genericTrace_eq
#print axioms AlgebraicGeometry.genericTrace_smul
#print axioms AlgebraicGeometry.genericTrace_germ
#print axioms AlgebraicGeometry.exists_forall_smul_eq_germ
#print axioms AlgebraicGeometry.exists_linearMap_smul_eq_germ
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/StalkMaps/GenericPoint.lean`):
#print axioms AlgebraicGeometry.genericPushforwardStalkMap_smul
#print axioms AlgebraicGeometry.genericPushforwardStalkMap_germ
-- (`library/Preliminaries/CommutativeAlgebra/DiscreteValuationRing/Different.lean`):
#print axioms exists_forall_eq_mul_of_forall_mem_maximalIdeal
#print axioms exists_notMem_mul_eq_zero

-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Blowup/CanonicalDegree.lean`):
#print axioms DCAG.Blowup.subschemeι_comp_toSpec
#print axioms DCAG.Blowup.exists_exceptional_iso_projectiveSpace
#print axioms DCAG.Blowup.isIntegral_subscheme_exceptionalIdealData
#print axioms DCAG.Blowup.eq_neg_of_properShriek_toSpec_iso
-- (`library/SchemeTheory/Divisors/Blowup/ClosedPoint.lean`):
#print axioms DCAG.Blowup.isIntegral_blowUpSpec
#print axioms DCAG.Blowup.isBirational_toSpec
#print axioms DCAG.Blowup.mem_isoOpen_toSpec
#print axioms DCAG.Blowup.isRegular_blowUpSpec_maximalIdeal
-- (`library/SchemeTheory/Divisors/Blowup/ClosedPointStalk.lean`):
#print axioms DCAG.Blowup.exists_isPartOfRegularSystemOfParameters_stalk
-- (`Scheme/CanonicalDivisors/Blowup/ExceptionalAdjunctionDegree.lean`):
#print axioms DCAG.Blowup.eq_neg_of_normal_tensor_iso
-- (`library/SchemeTheory/Divisors/Blowup/ExceptionalDivisorSheaf.lean`):
#print axioms DCAG.Blowup.nonempty_divisorSheaf_zsmul_iso
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/CanonicalDivisor/Blowup.lean`):
#print axioms DCAG.Blowup.canonicalDivisor_toSpec_maximalIdeal
#print axioms DCAG.Blowup.canonicalDivisor_toSpec_maximalIdeal_apply
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/BlowupStep.lean`):
#print axioms AlgebraicGeometry.exists_canonicalDivisor_eq_add_blowup
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/Localization.lean`):
#print axioms AlgebraicGeometry.canonicalDivisor_pullback_apply
#print axioms AlgebraicGeometry.exists_canonicalDivisor_eq_fromSpecStalk
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/PrimeElement.lean`):
#print axioms AlgebraicGeometry.exists_divisor_eq_zero_and_canonicalDivisor_eq_add
-- (`Scheme/CanonicalDivisors/CanonicalDivisor/RegularParameters.lean`):
#print axioms AlgebraicGeometry.sum_sub_one_le_canonicalDivisor_of_isRegularLocalRing
-- (`Scheme/CanonicalDivisors/Discrepancy/RegularParameters.lean`):
#print axioms AlgebraicGeometry.exists_divisor_eq_zero_of_isRegularLocalRing
#print axioms AlgebraicGeometry.sum_sub_one_le_discrepancy_of_isRegularLocalRing
-- (`library/SchemeTheory/Divisors/DivisorIdeal/Integral.lean`):
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.mem_ideal_iff_germ_mem_maximalIdeal
#print axioms AlgebraicGeometry.divisorIdeal_neg_single
-- (`library/SchemeTheory/Divisors/DivisorSheaf/RationalSection.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.nonempty_iso_divisorSheaf_of_isOrderAt
-- (`library/SchemeTheory/Divisors/GenericFunctions/SpecToStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.genericPullback_specToGeneric
#print axioms AlgebraicGeometry.Scheme.Hom.orderAt_specToGeneric
-- (`Scheme/CanonicalDivisors/RationalSection/DivisorSheaf.lean`):
#print axioms AlgebraicGeometry.RationalSection.nonempty_iso_divisorSheaf_divisor
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperTrace/ShiftedModule.lean`):
#print axioms DCAG.Duality.nonempty_properShriek_obj_iso_of_isIso
#print axioms DCAG.Duality.nonempty_properShriek_subschemeι_obj_iso
#print axioms DCAG.Duality.nonempty_properShriek_projToSpecCoeff_obj_iso
-- (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/RegularConnected.lean`):
#print axioms DCAG.Duality.IsDualizingComplex.exists_isInvertible_iso_shift
-- (`library/SchemeTheory/MorphismsOfSchemes/Birational/Denominator.lean`):
#print axioms AlgebraicGeometry.IsBirational.injective_specToStalk
#print axioms AlgebraicGeometry.IsBirational.exists_hasDenominator
-- (`Scheme/CanonicalDivisors/Discrepancy/StrictNormalCrossings.lean`):
#print axioms AlgebraicGeometry.exists_sum_mul_sub_one_le_discrepancy
#print axioms AlgebraicGeometry.exists_le_discrepancy
#print axioms AlgebraicGeometry.neg_one_lt_discrepancy_of_isRegular
-- (`library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/Pairs/LogResolution.lean`):
#print axioms AlgebraicGeometry.isKltPair_of_isRegular
#print axioms AlgebraicGeometry.IsLogResolution.isKltPair_iff
#print axioms AlgebraicGeometry.IsLogResolution.isKltPair_morphismRestrict
-- (`library/SchemeTheory/PropertiesOfSchemes/Excellent.lean`):
#print axioms AlgebraicGeometry.IsExcellentScheme.isExcellent_stalk
-- (`library/SchemeTheory/Divisors/GenericFunctions/SpecToStalk.lean`):
#print axioms AlgebraicGeometry.Scheme.Hom.specToGeneric
