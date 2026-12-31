/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometryFull

/-!
# Axiom audit of the toric schemes in the third tier

The `#print axioms` lines of the declarations on toric schemes, their canonical forms and their
kernels; each must report only `propext`, `Classical.choice` and `Quot.sound`. It needs the full
build.
-/

-- The degree of the canonical sheaf of a toric variety on curves
#print axioms DCAG.Toric.exists_cosection_canonicalForms
#print axioms DCAG.Toric.exists_notMem_opensRange_of_isCurve
#print axioms DCAG.Toric.exists_smul_torusForm_of_mem_span
#print axioms DCAG.Toric.inv_character_notMem_regularAt
#print axioms DCAG.Toric.invertibleCurveDegree_canonicalForms_neg
#print axioms DCAG.Toric.invertibleCurveDegree_neg_of_derivedPullbackModules_iso
#print axioms DCAG.Toric.mem_range_of_mem_basicOpen_character
#print axioms DCAG.Toric.torusForm_mem_span
-- Stable affine neighbourhoods in a toric variety
#print axioms DCAG.Toric.exists_isAffineOpen_isStable_splitTorus
#print axioms DCAG.Toric.isSeparated_left
#print axioms DCAG.Toric.le_orbitOpen
#print axioms DCAG.Toric.mem_orbitOpen
#print axioms DCAG.Toric.orbitOpen
#print axioms DCAG.Toric.translateLeft_preimage_basicOpen
#print axioms DCAG.Toric.translateLeft_preimage_orbitOpen
-- Stable affine open subschemes of a toric variety
#print axioms DCAG.Toric.eq_top_of_forall_rescale_preimage_eq
#print axioms DCAG.Toric.existsUnique_isRationalCone
#print axioms DCAG.Toric.finiteType_functionSubalgebra
#print axioms DCAG.Toric.functionSubalgebra
#print axioms DCAG.Toric.top_le_preimage_of_forall_translate_preimage
#print axioms DCAG.Toric.top_le_preimage_of_isStable
-- The cones of the stable affine open subschemes of a toric variety
#print axioms DCAG.Toric.IsStable.inf
#print axioms DCAG.Toric.coneOf
#print axioms DCAG.Toric.coneOf_inf
#print axioms DCAG.Toric.dualMonoid_coneOf
#print axioms DCAG.Toric.isRationalCone_coneOf
#print axioms DCAG.Toric.isStable_basicOpen
#print axioms DCAG.Toric.mem_coneOf
#print axioms DCAG.Toric.mem_coneOf_basicOpen_iff
#print axioms DCAG.Toric.mem_regularMonoid
#print axioms DCAG.Toric.mem_regularMonoid_iff_mem_range
#print axioms DCAG.Toric.neg_mem_regularMonoid_basicOpen
#print axioms DCAG.Toric.nonempty_of_top_le_preimage
#print axioms DCAG.Toric.range_restrictTorus_eq
#print axioms DCAG.Toric.regularMonoid
#print axioms DCAG.Toric.regularMonoid_anti
#print axioms DCAG.Toric.regularMonoid_inf
-- Finite extensions of the field of Laurent series
#print axioms PowerSeries.finite_integralClosure
#print axioms PowerSeries.nonempty_algEquiv_of_finite
-- The points of an affine variety with values in the power series ring
#print axioms AlgHom.exists_injective_powerSeries
-- The points of an affine monoid scheme
#print axioms DCAG.Toric.monoidPoint
#print axioms DCAG.Toric.monoidPoint_injective
#print axioms DCAG.Toric.monoidPoint_left
#print axioms DCAG.Toric.monoidPoint_mul
#print axioms DCAG.Toric.monoidPoint_surjective
#print axioms DCAG.Toric.torusPoint_comp_monoidSchemeMap
#print axioms DCAG.Toric.torusPoint_smul_monoidPoint
-- Limits of one-parameter subgroups in an affine toric variety
#print axioms DCAG.Toric.IsRationalCone.one_tmul_mem_relInterior_iff
#print axioms DCAG.Toric.exists_limit_iff
#print axioms DCAG.Toric.limitCharacter
#print axioms DCAG.Toric.limitCharacter_apply
#print axioms DCAG.Toric.limitPoint
#print axioms DCAG.Toric.limitPoint_eq_iff
#print axioms DCAG.Toric.limitPoint_eq_iff_forall
#print axioms DCAG.Toric.limit_eq
#print axioms DCAG.Toric.nonneg_of_one_tmul_mem
#print axioms DCAG.Toric.oneParameterSubgroup
-- The orbits of an affine toric variety
#print axioms DCAG.Toric.apply_ne_zero_iff_of_mem_orbit
#print axioms DCAG.Toric.bijOn_faceOrbit
#print axioms DCAG.Toric.coneAction
#print axioms DCAG.Toric.existsUnique_limitPoint_mem
#print axioms DCAG.Toric.exists_apply_ne_zero_iff_orbit_subset_closure
#print axioms DCAG.Toric.exists_forall_orbit_subset_closure
#print axioms DCAG.Toric.exists_mem_orbit_limitPoint
#print axioms DCAG.Toric.faceOrbit
#print axioms DCAG.Toric.faceOrbit_eq_orbit
#print axioms DCAG.Toric.imagePoint_mem_closure_of_forall
#print axioms DCAG.Toric.imagePoint_smul_mem_orbitSet
#print axioms DCAG.Toric.image_faceOrbit_eq_orbitSet
#print axioms DCAG.Toric.le_iff_faceOrbit_subset_closure
#print axioms DCAG.Toric.limitPoint_eq_of_mem_orbit
#print axioms DCAG.Toric.mem_asIdeal_imagePoint
#print axioms DCAG.Toric.orbitSet
#print axioms DCAG.Toric.orbitSet_comp
-- The affine open subschemes of the orbits of a toric variety
#print axioms DCAG.Toric.existsUnique_forall_mem_iff_orbitSet_subset_closure
#print axioms DCAG.Toric.exists_mem_basicOpen_iff_orbitSet_subset_closure
#print axioms DCAG.Toric.exists_mem_forall_orbitSet_subset_closure
#print axioms DCAG.Toric.imagePoint_mem_of_orbitSet_subset_closure
-- Tori and toric varieties over an arbitrary field
#print axioms DCAG.Toric.IsToric.of_iso
#print axioms DCAG.Toric.isArithmeticToric_self_iff
-- Tori and toric varieties over an arbitrary field
#print axioms DCAG.Toric.IsArithmeticToric
#print axioms DCAG.Toric.IsArithmeticToric.isToric
#print axioms DCAG.Toric.IsArithmeticToric.locallyOfFinitePresentation
#print axioms DCAG.Toric.IsArithmeticToric.quasiCompact
#print axioms DCAG.Toric.IsArithmeticToric.quasiSeparated
#print axioms DCAG.Toric.IsArithmeticToricVariety
#print axioms DCAG.Toric.IsArithmeticToricVariety.exists_isToricVariety
#print axioms DCAG.Toric.IsArithmeticToricVariety.locallyOfFinitePresentation
#print axioms DCAG.Toric.IsArithmeticToricVariety.quasiCompact
#print axioms DCAG.Toric.IsArithmeticToricVariety.quasiSeparated
#print axioms DCAG.Toric.IsToric
#print axioms DCAG.Toric.IsTorus
#print axioms DCAG.Toric.IsTorus.isSplitTorus
#print axioms DCAG.Toric.fieldExtension
-- The boundary divisors of a toric variety
#print axioms DCAG.Toric.algebraMap_mem_regularAt
#print axioms DCAG.Toric.chart
#print axioms DCAG.Toric.functionFieldMap_translate_toFunctionField
#print axioms DCAG.Toric.inv_toFunctionField_single
#print axioms DCAG.Toric.isLocallyNoetherian_left
#print axioms DCAG.Toric.isOpenImmersion_chart
#print axioms DCAG.Toric.noetherianSpace_left
#print axioms DCAG.Toric.nontrivial_of_addMonoidAlgebra
#print axioms DCAG.Toric.single_div_mem_regularAt
#print axioms DCAG.Toric.toFunctionField_single_mul_neg
#print axioms DCAG.Toric.translateLeft
#print axioms DCAG.Toric.translateLeft_hom
#print axioms DCAG.Toric.translateLeft_mul_apply
#print axioms DCAG.Toric.translateLeft_one_apply
#print axioms DCAG.Toric.translate_apply_eq_self
#print axioms DCAG.Toric.translate_mem_opensRange_iff
-- Canonical forms on a toric variety
#print axioms DCAG.Toric.exists_genericSection_mem_canonicalForms_iff_mem_span
#print axioms DCAG.Toric.genericSection_mem_canonicalForms_iff_mem_span
-- The covering of a toric variety by affine toric varieties
#print axioms DCAG.Toric.existsUnique_isRationalCone_of_iso
#print axioms DCAG.Toric.exists_isAffineOpen_isStable
#print axioms DCAG.Toric.isStable_scalarRestriction_iff
#print axioms DCAG.Toric.isToricVariety_scalarRestriction
#print axioms DCAG.Toric.opensRange_le_of_top_le_preimage_comp
-- The ring of an affine toric variety
#print axioms DCAG.Toric.IsRationalCone.exists_family
#print axioms DCAG.Toric.coe_monoidSubalgebraEquiv
#print axioms DCAG.Toric.coeff_mapDomain_subtype
#print axioms DCAG.Toric.exists_mapDomain_eq
#print axioms DCAG.Toric.isCohenMacaulayRing_monoidSubalgebra
#print axioms DCAG.Toric.isDomain_addMonoidAlgebra_addSubmonoid
#print axioms DCAG.Toric.isIntegrallyClosed_monoidSubalgebra
#print axioms DCAG.Toric.isNoetherianRing_monoidSubalgebra
#print axioms DCAG.Toric.mapDomain_subtype_injective
#print axioms DCAG.Toric.monoidSubalgebraEquiv
-- Toric varieties which share an open subscheme
#print axioms DCAG.Toric.IsToricVariety.comp_of_isModHom
#print axioms DCAG.Toric.liftOverOpen_comp
#print axioms DCAG.Toric.liftOverOpen_comp_assoc
-- The fan of a toric variety
#print axioms DCAG.Toric.exists_finite_cover
#print axioms DCAG.Toric.exists_isFan
#print axioms DCAG.Toric.fanOf
#print axioms DCAG.Toric.isFan_fanOf
-- Descent of morphisms and actions along an extension of the base field
#print axioms DCAG.Toric.IsStable.of_fieldExtension
#print axioms DCAG.Toric.exists_fieldExtension_map_eq
#print axioms DCAG.Toric.exists_modObj_of_fieldExtension
#print axioms DCAG.Toric.exists_modObj_of_isBaseChangeOf
#print axioms DCAG.Toric.isNoetherian_tensorObj_left
#print axioms DCAG.Toric.IsTorus.locallyOfFiniteType_and_quasiCompact
#print axioms DCAG.Toric.fieldExtensionOverOpenIso
#print axioms DCAG.Toric.fieldExtensionOverOpenIso_hom_comp_overOpenι
#print axioms DCAG.Toric.fieldExtensionOverOpenIso_hom_comp_overOpenι_assoc
#print axioms DCAG.Toric.fieldExtensionOverOpenIso_hom_left_comp
#print axioms DCAG.Toric.fieldExtensionOverOpenIso_hom_left_comp_assoc
#print axioms DCAG.Toric.fieldExtension_hom_ext_iff
#print axioms DCAG.Toric.fieldExtension_map_left_comp_proj
#print axioms DCAG.Toric.fieldExtension_map_left_comp_proj_assoc
#print axioms DCAG.Toric.instFaithfulFieldExtension
#print axioms DCAG.Toric.isBaseChangeOf_iff
#print axioms DCAG.Toric.isIso_of_isIso_fieldExtension_map
#print axioms DCAG.Toric.isModHom_fieldExtension_map_comp_overOpenι
#print axioms DCAG.Toric.isPullback_fieldExtension_map_left
#print axioms DCAG.Toric.isPullback_whiskerLeft_left
#print axioms DCAG.Toric.isSchemeTheoreticallyDominant_fieldExtension_map
#print axioms DCAG.Toric.singleton_fieldExtensionProj_mem_fpqcPrecoverage
#print axioms DCAG.Toric.μ_comp_fieldExtension_map_smul
-- Descent of morphisms and actions along an extension of the base field
#print axioms DCAG.Toric.IsBaseChangeOf
#print axioms DCAG.Toric.fieldExtensionProj
-- The monoid ring of a half-space
#print axioms DCAG.Toric.boundaryHom
#print axioms DCAG.Toric.boundaryHom_eq_zero_iff
#print axioms DCAG.Toric.coeff_boundaryHom
#print axioms DCAG.Toric.halfSpace
#print axioms DCAG.Toric.isNoetherianRing_halfSpace
#print axioms DCAG.Toric.mem_halfSpace
-- The monoid ring of the lattice points of a dual cone
#print axioms DCAG.Toric.exists_algebra_exists_retraction
#print axioms DCAG.Toric.exists_isLocalization
#print axioms DCAG.Toric.fg_of_mem_iff
#print axioms DCAG.Toric.finiteType_addMonoidAlgebra
#print axioms DCAG.Toric.isDomain_addMonoidAlgebra_prod
#print axioms DCAG.Toric.isIntegrallyClosed_addMonoidAlgebra
#print axioms DCAG.Toric.isIntegrallyClosed_addMonoidAlgebra_prod
#print axioms DCAG.Toric.mem_range_valuesHom_of_add
#print axioms DCAG.Toric.valuesHom
#print axioms DCAG.Toric.valuesHom_injective
-- The ring of the lattice points of a dual cone is Cohen-Macaulay
#print axioms DCAG.Toric.isCohenMacaulay_addMonoidAlgebra
#print axioms DCAG.Toric.localMonoid
#print axioms DCAG.Toric.mem_localMonoid
-- The depth of the ring of a cone at the vertex
#print axioms DCAG.Toric.exists_faceDim_le_depth_self
#print axioms DCAG.Toric.faceDim_le_depth
-- Lattice points of the faces of a rational cone
#print axioms DCAG.Toric.add_mem_conePoints_Ici
#print axioms DCAG.Toric.coeff_restrict
#print axioms DCAG.Toric.coneMonoid
#print axioms DCAG.Toric.conePoints
#print axioms DCAG.Toric.depth_conePoints_le
#print axioms DCAG.Toric.exact_mulFace_restrict
#print axioms DCAG.Toric.exists_addSubgroup_forall_apply_le
#print axioms DCAG.Toric.le_depth_Ici_of_le_depth_Ioi
#print axioms DCAG.Toric.mem_coneMonoid
#print axioms DCAG.Toric.mem_conePoints
#print axioms DCAG.Toric.mem_zeros
#print axioms DCAG.Toric.mulFace
#print axioms DCAG.Toric.mulFace_injective
#print axioms DCAG.Toric.mulFace_pow_apply
#print axioms DCAG.Toric.restrict
#print axioms DCAG.Toric.restrict_surjective
#print axioms DCAG.Toric.sub_mem_conePoints_Ici
#print axioms DCAG.Toric.zeros
#print axioms DCAG.Toric.zeros_add_subset
-- The local ring of a cone at the vertex
#print axioms DCAG.Toric.isMaximalCohenMacaulay_of_vertex
-- The complex of the faces of a rational cone
#print axioms DCAG.Toric.IsAcyclic
#print axioms DCAG.Toric.IsAcyclic.union
#print axioms DCAG.Toric.IsAcyclicVisible
#print axioms DCAG.Toric.IsFace
#print axioms DCAG.Toric.IsFace.inter
#print axioms DCAG.Toric.IsGenerator
#print axioms DCAG.Toric.IsGenerator.congr
#print axioms DCAG.Toric.boundary
#print axioms DCAG.Toric.exists_apply_add_smul_eq_zero
#print axioms DCAG.Toric.exists_boundary_ne_zero
#print axioms DCAG.Toric.exists_eq_add_faceDiff
#print axioms DCAG.Toric.exists_forall_lt_mul
#print axioms DCAG.Toric.exists_isFace_forall_subset
#print axioms DCAG.Toric.exists_of_faceDiff_ne_zero
#print axioms DCAG.Toric.exists_visibleFaces_eq
#print axioms DCAG.Toric.exists_zeros_eq_forall_mul_eq
#print axioms DCAG.Toric.faceDiff
#print axioms DCAG.Toric.faceDiff_apply
#print axioms DCAG.Toric.faceDiff_boundary
#print axioms DCAG.Toric.faceDiff_eq_sum
#print axioms DCAG.Toric.faceDiff_faceDiff
#print axioms DCAG.Toric.faceDiff_indicator
#print axioms DCAG.Toric.faceDiff_single
#print axioms DCAG.Toric.faceDim
#print axioms DCAG.Toric.faceDim_add_one_of_minimal
#print axioms DCAG.Toric.faceDim_lt
#print axioms DCAG.Toric.faceSpan
#print axioms DCAG.Toric.isAcyclic_empty
#print axioms DCAG.Toric.isAcyclic_not_subset
#print axioms DCAG.Toric.isAcyclic_subfaces
#print axioms DCAG.Toric.isAcyclic_subfaces_of_isGenerator
#print axioms DCAG.Toric.isAcyclic_visibleFaces
#print axioms DCAG.Toric.isFace_univ
#print axioms DCAG.Toric.isGenerator_boundary
#print axioms DCAG.Toric.isGenerator_boundary_of_isFace
#print axioms DCAG.Toric.isGenerator_boundary_of_minimal
#print axioms DCAG.Toric.isGenerator_boundary_or
#print axioms DCAG.Toric.mem_faceSpan
#print axioms DCAG.Toric.mem_faceSpan_of_forall_nonneg
#print axioms DCAG.Toric.mem_faceSpan_of_minimal
#print axioms DCAG.Toric.of_boundary_ne_zero
#print axioms DCAG.Toric.properFaces
#print axioms DCAG.Toric.properFaces_subset_of_mem
#print axioms DCAG.Toric.properFaces_subset_subfaces
#print axioms DCAG.Toric.properFaces_subset_visibleFaces
#print axioms DCAG.Toric.subfaces
#print axioms DCAG.Toric.support_faceDiff_subset
#print axioms DCAG.Toric.visibleFaces
-- The resolution of the boundary of a cone by its faces
#print axioms DCAG.Toric.FaceModules
#print axioms DCAG.Toric.boundaryMap
#print axioms DCAG.Toric.boundaryMap_injective
#print axioms DCAG.Toric.coeffAt
#print axioms DCAG.Toric.coeffAt_apply
#print axioms DCAG.Toric.coeffAt_boundaryMap
#print axioms DCAG.Toric.coeffAt_eq_zero
#print axioms DCAG.Toric.coeffAt_faceMap
#print axioms DCAG.Toric.coeff_boundaryMap
#print axioms DCAG.Toric.coeff_faceMap
#print axioms DCAG.Toric.coeff_faceRestrict
#print axioms DCAG.Toric.coeff_sum
#print axioms DCAG.Toric.exists_boundaryMap_eq
#print axioms DCAG.Toric.exists_coeffAt_eq
#print axioms DCAG.Toric.exists_faceMap_eq
#print axioms DCAG.Toric.exists_finset_coeffAt
#print axioms DCAG.Toric.faceDiff_congr
#print axioms DCAG.Toric.faceDim_le_depth_Ioi_add_one
#print axioms DCAG.Toric.faceMap
#print axioms DCAG.Toric.faceMap_boundaryMap
#print axioms DCAG.Toric.faceMap_faceMap
#print axioms DCAG.Toric.faceModules_ext
#print axioms DCAG.Toric.faceRestrict
#print axioms DCAG.Toric.of_coeffAt_ne_zero
#print axioms DCAG.Toric.support_coeffAt
-- Modules spanned by monomials
#print axioms DCAG.Toric.ConvexSet
#print axioms DCAG.Toric.MonomialModule
#print axioms DCAG.Toric.MonomialModule.action
#print axioms DCAG.Toric.MonomialModule.coe_shift
#print axioms DCAG.Toric.MonomialModule.coeff
#print axioms DCAG.Toric.MonomialModule.coeff_add
#print axioms DCAG.Toric.MonomialModule.coeff_monomial
#print axioms DCAG.Toric.MonomialModule.coeff_ofCoeff
#print axioms DCAG.Toric.MonomialModule.coeff_shiftₗ_of_mem
#print axioms DCAG.Toric.MonomialModule.coeff_shiftₗ_of_notMem
#print axioms DCAG.Toric.MonomialModule.coeff_smul
#print axioms DCAG.Toric.MonomialModule.coeff_zero
#print axioms DCAG.Toric.MonomialModule.exists_finset_coeff
#print axioms DCAG.Toric.MonomialModule.ext
#print axioms DCAG.Toric.MonomialModule.induction_linear
#print axioms DCAG.Toric.MonomialModule.linearMap_ext
#print axioms DCAG.Toric.MonomialModule.monomial
#print axioms DCAG.Toric.MonomialModule.nonempty_linearEquiv
#print axioms DCAG.Toric.MonomialModule.ofCoeff
#print axioms DCAG.Toric.MonomialModule.shift
#print axioms DCAG.Toric.MonomialModule.shift_apply
#print axioms DCAG.Toric.MonomialModule.shiftₗ
#print axioms DCAG.Toric.MonomialModule.shiftₗ_comp
#print axioms DCAG.Toric.MonomialModule.shiftₗ_monomial_of_mem
#print axioms DCAG.Toric.MonomialModule.shiftₗ_monomial_of_notMem
#print axioms DCAG.Toric.MonomialModule.shiftₗ_zero
#print axioms DCAG.Toric.MonomialModule.single_smul
-- Affine toric varieties
#print axioms DCAG.Toric.isMonHom_monoidSchemeMap
#print axioms DCAG.Toric.isToricVariety_monoidSchemeMap
#print axioms DCAG.Toric.monoidScheme
#print axioms DCAG.Toric.monoidSchemeAction
#print axioms DCAG.Toric.monoidSchemeMap
#print axioms DCAG.Toric.monoidSchemeMap_left
-- Stable subalgebras of the group algebra of a lattice
#print axioms DCAG.Toric.closure_eq_top_of_forall_exists_mul_mem
#print axioms DCAG.Toric.existsUnique_isRationalCone_eq_monoidSubalgebra
#print axioms DCAG.Toric.exists_eq_monoidSubalgebra
#print axioms DCAG.Toric.fg_of_finiteType_monoidSubalgebra
#print axioms DCAG.Toric.monoidSubalgebra_injective
#print axioms DCAG.Toric.single_one_mem_monoidSubalgebra
-- The points of a split torus
#print axioms DCAG.Toric.exists_pow_eq_torusPoint
#print axioms DCAG.Toric.locallyOfFiniteType_splitTorus
#print axioms DCAG.Toric.torusPointHom
#print axioms DCAG.Toric.torusPoint_mul
#print axioms DCAG.Toric.torusPoint_surjective
-- Toric varieties have pseudo-rational singularities
#print axioms DCAG.Toric.character_mem_regularAt
#print axioms DCAG.Toric.exists_isRationalCone_mem_opensRange
#print axioms DCAG.Toric.finrank_eq_of_isToricVariety
#print axioms DCAG.Toric.finrank_eq_of_topologicalKrullDim_eq
#print axioms DCAG.Toric.hasPseudoRationalSingularities_of_isToricVariety
#print axioms DCAG.Toric.isCohenMacaulay_of_isToricVariety
#print axioms DCAG.Toric.pullbackForms_mem_integralForms_stalk
#print axioms DCAG.Toric.pullbackForms_mem_integralForms_stalk_of_isToricVariety
-- Forms on the torus and on a half-space
#print axioms DCAG.Toric.algebraMap_eq_of_forall_single
#print axioms DCAG.Toric.det_eq_zero_of_forall_eq_zero
#print axioms DCAG.Toric.integralForms_le_supportedForms
#print axioms DCAG.Toric.isFractionRing_addMonoidAlgebra
#print axioms DCAG.Toric.isLocalizationAway_addMonoidAlgebra
#print axioms DCAG.Toric.isRegularInHeightOne_halfSpace_iff
#print axioms DCAG.Toric.isRegularInHeightOne_torus_iff
#print axioms DCAG.Toric.map_multiples_eq_powers
#print axioms DCAG.Toric.mem_supportedForms_iff
#print axioms DCAG.Toric.supportedForms
#print axioms DCAG.Toric.supportedForms_mono
-- Forms on an affine toric variety
#print axioms DCAG.Toric.IsRationalCone.character_smul_torusForm_mem_integralForms
#print axioms DCAG.Toric.exists_single_notMem_or_exists_isRayGenerator
#print axioms DCAG.Toric.isLocalizationAway_halfSpace
#print axioms DCAG.Toric.isLocalizationAway_of_mem_positiveCharacters
#print axioms DCAG.Toric.isRegularInHeightOne_dualMonoid_iff
#print axioms DCAG.Toric.isRegularInHeightOne_iff_mem_span
#print axioms DCAG.Toric.isRegularInHeightOne_iff_mem_span_of_ringEquiv
#print axioms DCAG.Toric.linearIndependent_character_smul_torusForm
#print axioms DCAG.Toric.mem_supportedForms_positiveCharacters_iff
-- Split tori are smooth
#print axioms DCAG.Toric.isRegularLocalRing_stalk_of_mem_opensRange
#print axioms DCAG.Toric.smooth_of_isSplitTorus
-- Stable open subschemes and equivariant morphisms
#print axioms DCAG.Toric.IsStable.isModHom_iff
#print axioms DCAG.Toric.IsStable.isModHom_overOpenι
#print axioms DCAG.Toric.isModHom_of_forall_translate_comp
#print axioms DCAG.Toric.isStable_iff_le
#print axioms DCAG.Toric.isStable_of_forall_imagePoint_mem
#print axioms DCAG.Toric.isStable_of_forall_translate_preimage
-- The action maps a stable open subscheme into itself
#print axioms DCAG.Toric.IsStable.range_le
-- The restriction of an action to a stable open subscheme
#print axioms DCAG.Toric.IsStable.modObj
-- The restriction of an action and the inclusion
#print axioms DCAG.Toric.IsStable.smul_comp_overOpenι
-- The restriction of an action to a stable open subscheme, as a morphism
#print axioms DCAG.Toric.IsStable.smul
-- The logarithmic volume form of a torus
#print axioms DCAG.Toric.algebraMap_character
#print axioms DCAG.Toric.character_smul_torusForm_mem_integralForms
#print axioms DCAG.Toric.character_smul_torusForm_mem_integralForms_of_forall_mem
#print axioms DCAG.Toric.character_smul_torusForm_mem_integralForms_of_pos
#print axioms DCAG.Toric.dlogCharacter_apply
#print axioms DCAG.Toric.exists_basis_eq_dlogCharacter
#print axioms DCAG.Toric.exists_linearMap_nonneg_iff
#print axioms DCAG.Toric.exists_smul_torusForm
#print axioms DCAG.Toric.mapExteriorPower_torusForm
#print axioms DCAG.Toric.smul_ιMulti_D_character_mem
#print axioms DCAG.Toric.torusForm_eq_or_eq_neg
#print axioms DCAG.Toric.torusForm_ne_zero
#print axioms DCAG.Toric.ιMulti_D_character
#print axioms DCAG.Toric.ιMulti_dlogCharacter
-- The invariant form of a torus
#print axioms DCAG.Toric.dlogCharacter
#print axioms DCAG.Toric.torusForm
-- The translations of a toric variety
#print axioms DCAG.Toric.IsStable.translate_preimage
#print axioms DCAG.Toric.mul_id_comp_eq_comp_translate
#print axioms DCAG.Toric.mul_id_comp_eq_comp_translate_assoc
#print axioms DCAG.Toric.mul_id_torusPoint_left
#print axioms DCAG.Toric.rescale_mem_range_restrictTorus
#print axioms DCAG.Toric.restrictTorus
#print axioms DCAG.Toric.spec_rescale_comp
#print axioms DCAG.Toric.torusPoint
-- Tori and toric varieties: the elements of $k[S]$
#print axioms DCAG.Toric.mem_monoidSubalgebra
-- Tori and toric varieties
#print axioms DCAG.Toric.IsSplitTorus
#print axioms DCAG.Toric.IsSplitTorus.exists_iso
#print axioms DCAG.Toric.IsStable
#print axioms DCAG.Toric.IsToricVariety
#print axioms DCAG.Toric.IsToricVariety.mul_comp
#print axioms DCAG.Toric.IsToricVariety.toIsNormal
#print axioms DCAG.Toric.IsToricVariety.toIsOpenImmersion
#print axioms DCAG.Toric.IsToricVariety.toIsVariety
#print axioms DCAG.Toric.monoidSubalgebra
#print axioms DCAG.Toric.splitTorus
-- Fourier–Mukai partners of arithmetic toric varieties
#print axioms DCAG.CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff
#print axioms DCAG.FieldKernels.dense_of_dense_preimage
#print axioms DCAG.FieldKernels.exists_isToricVariety_fieldExtension
#print axioms DCAG.FieldKernels.exists_isToricVariety_of_forall_iso
#print axioms DCAG.FieldKernels.exists_isToricVariety_of_pointLocus_eq
#print axioms DCAG.FieldKernels.exists_iso_of_isArithmeticToric
#print axioms DCAG.FieldKernels.isArithmeticToric_iff_of_isPartnerKernel
#print axioms DCAG.FieldKernels.isArithmeticToric_of_isPartnerKernel
#print axioms DCAG.FieldKernels.isIntegral_tensorObj_of_isToricVariety
#print axioms DCAG.FieldKernels.nonempty_of_pointLocus_eq
#print axioms DCAG.FieldKernels.nonempty_preimage_pointLocusFst
#print axioms DCAG.FieldKernels.nonempty_tensorObj_left
-- Fourier–Mukai partners of toric varieties
#print axioms DCAG.FieldKernels.exists_isToricVariety
#print axioms DCAG.FieldKernels.exists_isToricVariety_of_overIso
#print axioms DCAG.FieldKernels.exists_overIso_pointLocus
#print axioms DCAG.FieldKernels.isIntegral_and_isNoetherian_of_isToricVariety
#print axioms DCAG.FieldKernels.isNormal_of_isToricVariety
#print axioms DCAG.Toric.translate_comp_of_isModHom
#print axioms DCAG.Toric.exists_isAffineOpen_isStable_of_forall_translate_mem
#print axioms DCAG.Toric.exists_sections_of_forall_translate_mem
#print axioms AddMonoidAlgebra.exists_eq_single_of_isUnit
#print axioms AlgebraicGeometry.exists_sum_genericPullback_mul_torusCharacter_eq
#print axioms AlgebraicGeometry.exists_sum_eq_of_linearization
#print axioms AlgebraicGeometry.IsChartForm.isAffineOpen_preimage_basicOpen
#print axioms AlgebraicGeometry.IsChartForm.exists_isImmersion
#print axioms DCAG.Toric.exists_linearization_of_forall_translate_mem
#print axioms DCAG.Toric.exists_apply_translate_eq_add_orderAt
#print axioms AlgebraicGeometry.TorusData.preimage_eq_of_forall_le
#print axioms DCAG.Toric.exists_isOpenImmersion_spec
#print axioms DCAG.Toric.eq_of_coneOf_eq
#print axioms DCAG.Toric.exists_basicOpen_eq
#print axioms DCAG.Toric.exists_coneOf_eq_of_isFaceOf
#print axioms DCAG.Toric.exists_le_of_forall_exists_mem
#print axioms DCAG.Toric.isFaceOf_coneOf
#print axioms DCAG.Toric.val_genericPoints_eq
#print axioms DCAG.Toric.isUnit_genericFunctions_of_ne_zero
