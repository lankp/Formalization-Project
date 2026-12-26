/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the modules of `FourierMukaiFull` on the regular locus and the conic

The `#print axioms` lines of the declarations of the modules of `FourierMukaiFull.lean` on the
regular locus of a family, its singularity categories and the conic over `ℤ[√-3]`
([Lan26g, Sections 7 and 8]); each must report only `propext`, `Classical.choice` and `Quot.sound`.
It needs the full AxiomMath build.
-/

-- Hypersurfaces in regular local rings ([Lan26g, Lemma 8.4])
#print axioms IsRegularLocalRing.quotient_span_singleton_iff
-- The regular locus over an étale germ and the singularity categories ([Lan26g, 8.1, 8.2])
#print axioms FourierMukai.AlgebraicSpace.EtaleGerm.isRegularSpace_pullback_localHom_iff
#print axioms FourierMukai.AlgebraicSpace.setOf_isRegularSpace_pullback_localHom_eq
#print axioms FourierMukai.AlgebraicSpace.isOpen_compl_image_compl_regularLocus
#print axioms FourierMukai.SingularityCategory.isRegularSpace_iff_forall_isZero_dsg
#print axioms
  FourierMukai.SingularityCategory.compl_image_compl_regularLocus_subset_equivalenceLocus
#print axioms FourierMukai.SingularityCategory.isOpen_compl_image_compl_regularLocus_union
#print axioms
  FourierMukai.SingularityCategory.isOpen_compl_image_compl_regularLocus_union_of_isQuasiExcellentSpace
#print axioms FourierMukai.SingularityCategory.finite_compl_fullyFaithfulLocus
#print axioms FourierMukai.SingularityCategory.finite_compl_equivalenceLocus
#print axioms FourierMukai.SingularityCategory.full_and_faithful_transformSg_of_range_subset
#print axioms FourierMukai.SingularityCategory.isEquivalence_transformSg_of_range_subset
-- The localizations of a hypersurface; the regular locus of Spec ℤ[√-3] ([Lan26g, Example 8.5])
#print axioms IsRegularRing.isRegularLocalRing_atPrime_quotient_iff_of_isMaximal
#print axioms FourierMukai.Examples.ArithmeticConic.mem_regularLocus_spec_iff
#print axioms FourierMukai.Examples.ArithmeticConic.isRegularLocalRing_atPrime_span_five
#print axioms FourierMukai.Examples.ArithmeticConic.isExcellent_baseRing
-- The conic T₁T₂ = aT₀² over a Noetherian ring and over ℤ[√-3] ([Lan26g, Example 8.5])
#print axioms MvPolynomial.flat_quotient_span_singleton
#print axioms MvPolynomial.isRegularLocalRing_localization_atPrime
#print axioms RingHom.isLocalCompleteIntersection_of_ker_eq_span_singleton
#print axioms Stacks.Models.PlaneCurveModel.hasRingHomProperty_toSpec_of_dvd
#print axioms Stacks.Models.GenusZero.exists_isOpenImmersion_chartZero
#print axioms Stacks.Models.GenusZero.nonempty_chart_iso_spec
#print axioms FourierMukai.Examples.ArithmeticConic.flat_conicMap
#print axioms FourierMukai.Examples.ArithmeticConic.isGorenstein_conicMap
#print axioms Stacks.Models.GenusZero.exists_shortExact_conic
#print axioms FourierMukai.Examples.ArithmeticConic.isIso_constants_and_isZero_cohomology_conic
#print axioms
  FourierMukai.Examples.ArithmeticConic.isIso_constants_and_isZero_cohomology_conic_field
#print axioms FourierMukai.Examples.ArithmeticConic.isPullback_conic_five
#print axioms FourierMukai.Examples.ArithmeticConic.exists_stalk_conic_over_five
#print axioms FourierMukai.Examples.ArithmeticConic.isPullback_conic_primeTwo
#print axioms FourierMukai.Examples.ArithmeticConic.not_isRegularLocalRing_stalk_conic_over_primeTwo
#print axioms FourierMukai.Examples.ArithmeticConic.isProperHom_conic
#print axioms FourierMukai.Examples.ArithmeticConic.isFlatHom_conic
#print axioms FourierMukai.Examples.ArithmeticConic.isGorensteinHom_conic
#print axioms FourierMukai.Examples.ArithmeticConic.regularLocus_base
#print axioms FourierMukai.Examples.ArithmeticConic.notMem_regularLocus_of_ptsMap_conic_eq_pointTwo
#print axioms FourierMukai.Examples.ArithmeticConic.pointFive_mem_image_compl_regularLocus
#print axioms FourierMukai.Examples.ArithmeticConic.pointFive_ne_pointTwo
#print axioms FourierMukai.Examples.ArithmeticConic.exists_not_isZero_dsg_conic
#print axioms AlgebraicGeometry.Space.isIso_of_bijective_app_of_isTerminal
#print axioms
  AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_of_isZero_globalSectionsAb
#print axioms FourierMukai.Examples.isIso_structureUnit_of_isZero_rightDerived
#print axioms FourierMukai.Examples.isIso_structureUnit_of_isPullback
#print axioms FourierMukai.Examples.isIso_structureUnit_schemeSpaceMap
#print axioms FourierMukai.Examples.ArithmeticConic.isIso_structureUnit_conic
#print axioms FourierMukai.Examples.ArithmeticConic.isIso_structureUnit_of_isPullback_conic
#print axioms FourierMukai.Examples.ArithmeticConic.not_isZero_structureObj_space
#print axioms FourierMukai.Examples.ArithmeticConic.isZero_fibreTransform_structureObj_conic
#print axioms FourierMukai.Examples.ArithmeticConic.not_faithful_fibreTransform_conic
#print axioms FourierMukai.Examples.ArithmeticConic.not_fullyFaithfulOn_fibreTransform_conic
#print axioms FourierMukai.Examples.ArithmeticConic.fmLocus_eq_empty_and_FMLocus_eq_empty_conic
#print axioms FourierMukai.Examples.ArithmeticConic.dbCoh_idealSheaf_conic
#print axioms FourierMukai.Examples.ArithmeticConic.isRelPerfOver_idealSheaf_conic
#print axioms FourierMukai.Examples.ArithmeticConic.fullyFaithfulLocus_and_equivalenceLocus_conic
#print axioms FourierMukai.Examples.ArithmeticConic.nonempty_germTransformSg_conic_iso_shiftFunctor
-- The kernel of the graph and the regularity criterion ([Lan26g, Section 7])
#print axioms FourierMukai.SingularityCategory.nonempty_transformOver_graphKernel_iso
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_graphKernel
#print axioms
  FourierMukai.SingularityCategory.exists_spanTransform_properRightAdjointKernel_graphKernel_iso
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_properRightAdjointKernel_graphKernel
#print axioms FourierMukai.SingularityCategory.isOpen_fullyFaithfulLocus_graphKernel
#print axioms FourierMukai.SingularityCategory.isOpen_equivalenceLocus_graphKernel
#print axioms
  FourierMukai.SingularityCategory.isRelPerfOver_properRightAdjointKernel_of_distinguished
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_diagKernel
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_properRightAdjointKernel_diagKernel
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_properRightAdjointKernel_idealSheaf
#print axioms
  FourierMukai.SingularityCategory.isRegularSpace_iff_exists_isEquivalence_transformSg_idealSheaf
