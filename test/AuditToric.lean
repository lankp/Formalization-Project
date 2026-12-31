/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesAndAlgebraicGeometry

/-!
# Axiom audit of toric schemes and of the algebra they use

The `#print axioms` lines of the declarations on toric schemes, varieties and lattices that need
Mathlib alone; each must report only `propext`, `Classical.choice` and `Quot.sound`.
-/

-- The shift of a sheaf by a locally constant function
#print axioms AlgebraicGeometry.Scheme.Modules.levelSet
#print axioms AlgebraicGeometry.Scheme.Modules.locallyConstantShift
#print axioms AlgebraicGeometry.Scheme.Modules.locallyConstantShiftComplex
-- The image of a sum under an additive functor
#print axioms CategoryTheory.Functor.biprodObjIso
#print axioms CategoryTheory.Functor.map_lift_eq_lift_comp_biprodObjIso
-- Representing objects from adjunctions
#print axioms CategoryTheory.Adjunction.representableByLift
#print axioms CategoryTheory.Functor.RepresentableBy.compAdjunction
#print axioms CategoryTheory.Functor.RepresentableBy.nonempty_iso_rightAdjoint_obj
-- A coproduct as the sum of one summand and the others
#print axioms CategoryTheory.Limits.Cofan.inj_ofComplement
#print axioms CategoryTheory.Limits.Cofan.inj_ofComplement_assoc
#print axioms CategoryTheory.Limits.Cofan.inj_toComplement
#print axioms CategoryTheory.Limits.Cofan.inj_toComplement_assoc
#print axioms CategoryTheory.Limits.Cofan.inj_toComplement_self
#print axioms CategoryTheory.Limits.Cofan.inj_toComplement_self_assoc
#print axioms CategoryTheory.Limits.Cofan.inj_toSummand
#print axioms CategoryTheory.Limits.Cofan.inj_toSummand_assoc
#print axioms CategoryTheory.Limits.Cofan.inj_toSummand_self
#print axioms CategoryTheory.Limits.Cofan.inj_toSummand_self_assoc
#print axioms CategoryTheory.Limits.Cofan.ofComplement
#print axioms CategoryTheory.Limits.Cofan.ofComplement_toComplement
#print axioms CategoryTheory.Limits.Cofan.ofComplement_toSummand
#print axioms CategoryTheory.Limits.Cofan.toComplement
#print axioms CategoryTheory.Limits.Cofan.toSummand
#print axioms CategoryTheory.Limits.Cofan.toSummand_add_toComplement
-- Isomorphisms of functors of two and three variables
#print axioms CategoryTheory.NatIso.ofComponents₂
#print axioms CategoryTheory.NatIso.ofComponents₂_hom_app_app
#print axioms CategoryTheory.NatIso.ofComponents₂_inv_app_app
#print axioms CategoryTheory.NatIso.ofComponents₃
#print axioms CategoryTheory.NatIso.ofComponents₃_hom_app_app_app
#print axioms CategoryTheory.NatIso.ofComponents₃_inv_app_app_app
-- Natural families of morphisms on the image of a localization functor
#print axioms CategoryTheory.Functor.map_app_comp_map_comp
#print axioms CategoryTheory.Functor.naturality_of_fractions
#print axioms CategoryTheory.Functor.naturality_of_representatives
-- Projections and an action on a product of four objects
#print axioms CategoryTheory.CartesianMonoidalCategory.familyAct
#print axioms CategoryTheory.CartesianMonoidalCategory.familyFibre
#print axioms CategoryTheory.CartesianMonoidalCategory.familyFibre_familyFst
#print axioms CategoryTheory.CartesianMonoidalCategory.familyFibre_familySnd_familyAct
#print axioms CategoryTheory.CartesianMonoidalCategory.familyFst
#print axioms CategoryTheory.CartesianMonoidalCategory.familyProj
#print axioms CategoryTheory.CartesianMonoidalCategory.familyShear
#print axioms CategoryTheory.CartesianMonoidalCategory.familyShear_hom_snd
#print axioms CategoryTheory.CartesianMonoidalCategory.familyShear_hom_snd_assoc
#print axioms CategoryTheory.CartesianMonoidalCategory.familySnd
#print axioms CategoryTheory.CartesianMonoidalCategory.isPullback_familyBase
#print axioms CategoryTheory.CartesianMonoidalCategory.isPullback_familyFibre
#print axioms CategoryTheory.CartesianMonoidalCategory.isPullback_familyFst
#print axioms CategoryTheory.CartesianMonoidalCategory.isPullback_familyProj
#print axioms CategoryTheory.CartesianMonoidalCategory.isPullback_snd_fst_toUnit
-- Restriction of an action to a subobject
#print axioms CategoryTheory.ModObj.isModHom_restrict
-- Restriction of an action to a subobject
#print axioms CategoryTheory.ModObj.restrict
-- Translation by a global point of a group object
#print axioms CategoryTheory.ModObj.comp_translate
#print axioms CategoryTheory.ModObj.instIsIsoTranslate
#print axioms CategoryTheory.ModObj.lift_smul
#print axioms CategoryTheory.ModObj.lift_smul_assoc
#print axioms CategoryTheory.ModObj.translateIso
#print axioms CategoryTheory.ModObj.translateIso_hom
#print axioms CategoryTheory.ModObj.translateIso_inv
#print axioms CategoryTheory.ModObj.translate_comp
#print axioms CategoryTheory.ModObj.translate_comp_assoc
#print axioms CategoryTheory.ModObj.translate_mul
#print axioms CategoryTheory.ModObj.translate_one
-- Translation by a global point of a group object
#print axioms CategoryTheory.ModObj.translate
-- Actions and faithful monoidal functors
#print axioms CategoryTheory.ModObj.isModHom_of_comp_mono
#print axioms CategoryTheory.ModObj.ofFaithful
#print axioms CategoryTheory.ModObj.smul_comp_map
-- Functors which are fully faithful on a full subcategory
#print axioms CategoryTheory.ObjectProperty.hom_shift_eq_zero
#print axioms CategoryTheory.ObjectProperty.isField_end_obj
-- Homomorphisms from the integral closure, evaluated at `1`
#print axioms integralClosure.evalOne
-- Integrally closed domains
#print axioms IsIntegrallyClosed.of_retraction
#print axioms MvPolynomial.isIntegrallyClosed
-- Alternating maps and determinants
#print axioms AlternatingMap.apply_eq_det_smul
-- Bases adapted to a linear form
#print axioms Module.exists_basis_forall_succ_eq_zero
-- Spans under additive maps, and semilinear isomorphisms onto a line
#print axioms AddEquiv.exists_forall_eq_smul_of_finrank_eq_one
#print axioms Submodule.apply_mem_span_image_of_map_smul
#print axioms Submodule.smul_mem_of_mem_span
-- Lattices in tensor products over the fraction field
#print axioms Submodule.FG.exists_eq_span_singleton
#print axioms TensorProduct.injective_mk_of_ne_zero
-- Tensor products with a free module of rank one
#print axioms TensorProduct.bijective_mk_of_bijective_smul
#print axioms TensorProduct.existsUnique_addEquiv_tmul
-- Fraction fields and localizations
#print axioms IsFractionRing.of_isLocalization_of_isFractionRing
-- Subspaces of a monoid algebra stable under rescaling the monomials
#print axioms AddMonoidAlgebra.coeff_rescale
#print axioms AddMonoidAlgebra.exists_monoidHom_ne
#print axioms AddMonoidAlgebra.rescale
#print axioms AddMonoidAlgebra.rescale_single
#print axioms AddMonoidAlgebra.single_mem_of_forall_rescale_mem
-- Monoid algebras along an injective homomorphism of monoids
#print axioms AddMonoidAlgebra.comapDomainHom
#print axioms AddMonoidAlgebra.comapDomainHom_mapDomain
#print axioms AddMonoidAlgebra.comapDomainHom_mapDomain_mul
#print axioms AddMonoidAlgebra.isLocalization_mapDomain
-- Group algebras of lattices are smooth
#print axioms AddEquiv.mk.hcongr_6
#print axioms AddMonoidAlgebra.formallySmooth
#print axioms AddMonoidAlgebra.smooth
-- The group algebra of a free abelian group of finite rank is factorial
#print axioms AddMonoidAlgebra.isDomain
#print axioms AddMonoidAlgebra.uniqueFactorizationMonoid
#print axioms LaurentPolynomial.uniqueFactorizationMonoid
-- The ideal generated by the variables
#print axioms MvPolynomial.idealOfVars_eq_ker_constantCoeff
#print axioms MvPolynomial.isMaximal_map_idealOfVars
-- Faces of a finitely generated cone
#print axioms PointedCone.IsFaceOf.exists_mem_of_mem_hull
#print axioms PointedCone.isFaceOf_hull_singleton
-- Faces of dimension one
#print axioms PointedCone.IsFaceOf.hull_singleton_eq
-- Morphisms from objects placed in one degree that are surjective in cohomology
#print axioms DerivedCategory.exists_single_hom_epi_homology
-- Points which are irreducible components of a connected space
#print axioms TopologicalSpace.NoetherianSpace.eq_of_forall_isIrreducible_eq_singleton
#print axioms TopologicalSpace.NoetherianSpace.eq_singleton_of_forall_isIrreducible_eq_singleton
-- Rational points in open subsets of a group scheme
#print axioms AlgebraicGeometry.Over.eq_univ_of_forall_imagePoint_mem
#print axioms AlgebraicGeometry.Over.exists_imagePoint_eq
#print axioms AlgebraicGeometry.Over.exists_imagePoint_mem
#print axioms AlgebraicGeometry.Over.exists_mul_eq_of_isOpen
#print axioms AlgebraicGeometry.Over.imagePoint_comp
#print axioms AlgebraicGeometry.Over.imagePoint_injective
#print axioms AlgebraicGeometry.Over.isClosed_imagePoint
#print axioms AlgebraicGeometry.Over.isOpen_setOf_fibre_subset
-- Rational points in open subsets of a group scheme
#print axioms AlgebraicGeometry.Over.imagePoint
-- The points over which a closed subset has finite fibre
#print axioms AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton_iff_forall_quasiFiniteAt
#print axioms AlgebraicGeometry.Scheme.Hom.isOpen_finiteFibreLocus
#print axioms AlgebraicGeometry.Scheme.Hom.isOpen_setOf_finite_preimage_singleton
#print axioms AlgebraicGeometry.Scheme.Hom.mem_finiteFibreLocus
#print axioms IsClosed.isClosed_singleton_of_finite
-- The points over which a closed subset has finite fibre
#print axioms AlgebraicGeometry.Scheme.Hom.finiteFibreLocus
-- The graph of a morphism over a base
#print axioms AlgebraicGeometry.Scheme.Hom.graphSection_fst
#print axioms AlgebraicGeometry.Scheme.Hom.graphSection_fst_assoc
#print axioms AlgebraicGeometry.Scheme.Hom.graphSection_snd
#print axioms AlgebraicGeometry.Scheme.Hom.graphSection_snd_assoc
#print axioms AlgebraicGeometry.Scheme.Hom.instIsClosedImmersionGraphSectionOfIsSeparated
-- The graph of a morphism over a base
#print axioms AlgebraicGeometry.Scheme.Hom.graphSection
-- The constant sheaf of a vector space over the function field
#print axioms AlgebraicGeometry.Scheme.genericSection
#print axioms AlgebraicGeometry.Scheme.genericSheaf
-- The image of a stalk in the stalk at a generalization
#print axioms AlgebraicGeometry.Scheme.Modules.stalkCongrEquiv
#print axioms AlgebraicGeometry.Scheme.Modules.stalkImage
-- Restriction of functions along a morphism from the spectrum of a ring
#print axioms AlgebraicGeometry.Scheme.Hom.appLE_comp_appSpec
#print axioms AlgebraicGeometry.Scheme.Hom.appLE_comp_appSpec_assoc
#print axioms AlgebraicGeometry.Scheme.Hom.appLE_comp_appSpec_eq
#print axioms AlgebraicGeometry.Scheme.Hom.appSpec_comp_map
#print axioms AlgebraicGeometry.Scheme.Hom.appSpec_comp_map_assoc
#print axioms AlgebraicGeometry.Scheme.Hom.appSpec_injective
#print axioms AlgebraicGeometry.Scheme.Hom.exists_mul_mem_range_appSpec
#print axioms AlgebraicGeometry.Scheme.Hom.opensRange_le_of_top_le_preimage
#print axioms AlgebraicGeometry.Scheme.Hom.specMap_appSpec_fromSpec
#print axioms AlgebraicGeometry.Scheme.Hom.specMap_appSpec_fromSpec_assoc
-- Restriction of functions along a morphism from the spectrum of a ring
#print axioms AlgebraicGeometry.Scheme.Hom.appSpec
-- Rational cones and saturated submonoids of a lattice
#print axioms DCAG.Toric.IsRationalCone.eq_of_dualMonoid_eq
#print axioms DCAG.Toric.IsRationalCone.mem_iff
#print axioms DCAG.Toric.existsUnique_isRationalCone_dualMonoid_eq
-- Toric varieties which share an open subscheme
#print axioms DCAG.Toric.liftOverOpen
-- The rays of a rational cone
#print axioms DCAG.Toric.IsRationalCone.existsUnique_isRayGenerator
-- Ray generators of a rational cone
#print axioms DCAG.Toric.IsRationalCone.closure_dualMonoid
#print axioms DCAG.Toric.IsRationalCone.exists_add_nsmul_mem_dualMonoid
#print axioms DCAG.Toric.IsRationalCone.exists_eq_zero_and_pos
#print axioms DCAG.Toric.IsRationalCone.exists_finset_isRayGenerator
#print axioms DCAG.Toric.IsRationalCone.exists_linearForm_eq_zero_iff
#print axioms DCAG.Toric.IsRationalCone.mem_dualMonoid_iff
#print axioms DCAG.Toric.IsRationalCone.mem_positiveCharacters_iff
#print axioms DCAG.Toric.IsRationalCone.nonempty_positiveCharacters
#print axioms DCAG.Toric.eq_of_mem_hull_singleton
#print axioms DCAG.Toric.exists_hull_eq_of_ne_zero
#print axioms DCAG.Toric.exists_int_forall_sum_pos
#print axioms DCAG.Toric.mem_dualMonoid_iff_of_hull_eq
#print axioms DCAG.Toric.mem_hull_singleton_iff
#print axioms DCAG.Toric.one_tmul_injective
#print axioms DCAG.Toric.positiveCharacters_subset_dualMonoid
-- Ray generators of a rational cone
#print axioms DCAG.Toric.IsRayGenerator
#print axioms DCAG.Toric.IsRayGenerator.exists_eq_nsmul
#print axioms DCAG.Toric.IsRayGenerator.isFaceOf
#print axioms DCAG.Toric.IsRayGenerator.ne_zero
#print axioms DCAG.Toric.positiveCharacters
-- Open subschemes over a field
#print axioms DCAG.Toric.overOpen
#print axioms DCAG.Toric.overOpenι
-- The characters of a torus are multiplicative
#print axioms DCAG.Toric.character_add
#print axioms DCAG.Toric.character_neg
#print axioms DCAG.Toric.character_sum
#print axioms DCAG.Toric.character_zero
#print axioms DCAG.Toric.coe_character
-- The characters of a torus in a field
#print axioms DCAG.Toric.character
-- The range of an affine chart
#print axioms AlgebraicGeometry.Scheme.Hom.isIso_appSpec_opensRange
#print axioms AlgebraicGeometry.Scheme.Hom.nonempty_opensRange_spec
#print axioms AlgebraicGeometry.Scheme.Hom.top_le_preimage_opensRange
-- The homomorphism from the ring of an affine chart to the function field
#print axioms AlgebraicGeometry.Scheme.Hom.toFunctionField
-- The first projection of the generic point of a graph
#print axioms DCAG.FieldKernels.genericPoint_eq_fst_graphMap
-- The local rings and the residue field at the generic point of a graph
#print axioms DCAG.FieldKernels.functionFieldEquiv
#print axioms AlgebraicGeometry.Scheme.Hom.functionFieldMap
#print axioms DCAG.FieldKernels.genericGraphPoint
-- The projections of the graph
#print axioms DCAG.FieldKernels.fst_graphMap_apply
#print axioms DCAG.FieldKernels.graphMap_fst
#print axioms DCAG.FieldKernels.graphMap_fst_assoc
#print axioms DCAG.FieldKernels.graphMap_snd
#print axioms DCAG.FieldKernels.graphMap_snd_assoc
#print axioms DCAG.FieldKernels.graphSection_baseChangeInclusion
#print axioms DCAG.FieldKernels.graphSection_baseChangeInclusion_assoc
#print axioms DCAG.FieldKernels.snd_graphMap_apply
#print axioms DCAG.FieldKernels.stalkMap_fst_comp_stalkMap_graphMap
#print axioms DCAG.FieldKernels.stalkMap_snd_comp_stalkMap_graphMap
-- The graph of a pair of morphisms
#print axioms DCAG.FieldKernels.graphMap
-- The local rings at the points of the graph
#print axioms DCAG.FieldKernels.graphStalkEquivFst
#print axioms DCAG.FieldKernels.graphStalkEquivSnd
-- The fibres of the support of the kernel of a Fourier–Mukai equivalence
#print axioms DCAG.FieldKernels.fibreInclusionSnd
-- The integral transform of the residue field of a closed point
#print axioms DCAG.FieldKernels.baseChangeInclusion
#print axioms DCAG.FieldKernels.fibreInclusion
-- The family of the transforms of points under translations
#print axioms DCAG.FieldKernels.pointInclusion
-- Gluing objects along finitely many orthogonal adjunctions
#print axioms CategoryTheory.Adjunction.exists_forall_nonempty_iso
#print axioms CategoryTheory.Adjunction.nonempty_iso_biproduct
#print axioms CategoryTheory.Adjunction.nonempty_iso_of_forall_nonempty_iso
-- Algebraically independent power series
#print axioms PowerSeries.exists_algebraicIndependent
-- Prime ideals of the integral closure in a normal extension
#print axioms exists_galRestrict_comap_eq
-- The interiors of the faces of a rational cone
#print axioms DCAG.Toric.IsRationalCone.exists_mem_dualMonoid_forall_mem_iff
#print axioms DCAG.Toric.IsRationalCone.exists_mem_relInterior
#print axioms DCAG.Toric.IsRationalCone.exists_one_tmul_mem_relInterior
#print axioms DCAG.Toric.IsRationalCone.face_le_face_iff
#print axioms DCAG.Toric.IsRationalCone.mem_face_iff
#print axioms DCAG.Toric.IsRationalCone.mem_relInterior_iff
#print axioms DCAG.Toric.mem_relInterior
#print axioms DCAG.Toric.relInterior
