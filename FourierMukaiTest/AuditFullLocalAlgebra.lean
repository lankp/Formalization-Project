/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the modules of `FourierMukaiFull` on local algebra and complete intersections

The `#print axioms` lines of the declarations of the modules of `FourierMukaiFull.lean` on
supports, local complete intersections, cohomology growth, divided power algebras and minimal
resolutions; each must report only `propext`, `Classical.choice` and `Quot.sound`.  It needs the
full AxiomMath build.
-/

-- [Lan26l] §2.2 and §2.4: the support of an object of D(X), local complete intersection schemes
-- (`FourierMukai/ForStacks/AlgebraicGeometry/DerivedSupport.lean`,
-- `FourierMukai/ForStacks/AlgebraicGeometry/LocalCompleteIntersection.lean`,
-- `FourierMukai/ForStacks/RingTheory/`):
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_eq_iUnion
#print axioms AlgebraicGeometry.Scheme.Modules.mem_derivedSupp_iff
#print axioms AlgebraicGeometry.Scheme.Modules.supp_homologyFunctor_obj_subset_derivedSupp
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_subset_iff
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_eq_of_iso
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_eq_empty_of_isZero
#print axioms AlgebraicGeometry.Scheme.Modules.supp_homologyFunctor_obj_shift
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_shift
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_subset_union_of_distinguished
#print axioms AlgebraicGeometry.Scheme.Modules.derivedSupp_singleFunctor_obj
#print axioms AlgebraicGeometry.Scheme.Modules.isClosed_derivedSupp
#print axioms RingTheory.Sequence.isRegular_localizedModule_iff
#print axioms IsGlobalCompleteIntersection.height_comap_eq_height_add
#print axioms IsGlobalCompleteIntersection.exists_away_regularPresentation
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff
#print axioms AlgebraicGeometry.Scheme.IsLocalCompleteIntersection.of_isOpenImmersion
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersection_Spec_iff
#print axioms AlgebraicGeometry.Scheme.IsLocalCompleteIntersection.of_isRegularLocalRing_stalk
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersectionOver_iff
#print axioms AlgebraicGeometry.Scheme.finiteType_sections
#print axioms AlgebraicGeometry.Scheme.isScalarTower_sections_stalk
#print axioms AlgebraicGeometry.Scheme.nonempty_algEquiv_away_sections_basicOpen
#print axioms AlgebraicGeometry.Scheme.mem_basicOpen_of_notMem_primeIdealOf
#print axioms AlgebraicGeometry.Scheme.isCompleteIntersection_stalk_iff_exists_isGlobalCompleteIntersection_away
#print axioms AlgebraicGeometry.Scheme.isCompleteIntersection_stalk_of_isLocalCompleteIntersection_sections
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver
#print axioms AlgebraicGeometry.Scheme.exists_affineOpen_isGlobalCompleteIntersection
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersectionOver_iff_forall_isClosed
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_forall_isClosed
#print axioms AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_syntomic
#print axioms AlgebraicGeometry.Scheme.exists_affineOpen_regularPresentation
-- [GW20] Proposition 11.27 for integral schemes, used in [Lan26l] Lemma 5.4
-- (`FourierMukai/ForStacks/AlgebraicGeometry/CartierDivisorSheaf.lean`,
-- `FourierMukai/ForStacks/AlgebraicGeometry/CartierDivisorTensor.lean`):
#print axioms AlgebraicGeometry.Scheme.CartierDivisor.mem_submodule_iff
#print axioms AlgebraicGeometry.IsDivisorEmbedding.nonempty_iso
#print axioms AlgebraicGeometry.IsDivisorEmbedding.isInvertible
#print axioms AlgebraicGeometry.isDivisorEmbedding_ι
#print axioms AlgebraicGeometry.exists_isDivisorEmbedding
#print axioms AlgebraicGeometry.IsDivisorEmbedding.exists_tensor
#print axioms AlgebraicGeometry.Scheme.CartierDivisor.nonempty_tensorPower_iso
#print axioms AlgebraicGeometry.Scheme.CartierDivisor.exists_iso_sheaf
-- [Lan26l] Lemma 5.4, the coherent case
-- (`FourierMukai/ForStacks/AlgebraicGeometry/CohomologyShortExact.lean`,
-- `FourierMukai/ForStacks/AlgebraicGeometry/CohomologyGrowth.lean`):
#print axioms AlgebraicGeometry.finrank_cohomologyOverField_le_add_of_shortExact
#print axioms AlgebraicGeometry.finrank_cohomologyOverField_zero_le_of_shortExact
#print axioms AlgebraicGeometry.finrank_cohomologyOverField_succ_le_add_of_shortExact
#print axioms AlgebraicGeometry.finrankCohomologyTwist_eq_of_iso
#print axioms AlgebraicGeometry.finrankCohomologyTwist_succ
#print axioms AlgebraicGeometry.finrankCohomologyTwist_le_add_of_shortExact
#print axioms AlgebraicGeometry.finrankCohomologyTwist_zero_le_of_shortExact
#print axioms AlgebraicGeometry.finrankCohomologyTwist_succ_le_add_of_shortExact
#print axioms AlgebraicGeometry.finrankCohomologyTwist_pushforward
#print axioms AlgebraicGeometry.finrankCohomologyTwist_eq_twist_zero_of_natDimSupp_eq_zero
#print axioms AlgebraicGeometry.isBigO_finrankCohomologyTwist
#print axioms AlgebraicGeometry.twistedSheafIsoTensorPowModule
#print axioms AlgebraicGeometry.mono_homOfStalkMap
#print axioms AlgebraicGeometry.exists_mono_mono_of_over_iso
#print axioms AlgebraicGeometry.exists_mono_mono_free_of_isTorsionFree
#print axioms AlgebraicGeometry.isBigO_finrank_cohomologyOverField_tensorPow
-- [Lan26l] Lemma 5.4 (`lem:proper_field_estimates_cohomology`)
-- (`FourierMukai/ForStacks/AlgebraicGeometry/DerivedCohomologyGrowth.lean`):
#print axioms AlgebraicGeometry.Scheme.Modules.instAdditiveTensorRight
#print axioms AlgebraicGeometry.Scheme.Modules.instIsEquivalenceTensorRight
#print axioms AlgebraicGeometry.derivedTensorSingleIso
#print axioms AlgebraicGeometry.singleCompDerivedGlobalSectionsOverCompHomologyIso
#print axioms AlgebraicGeometry.homologyDerivedGlobalSectionsOverShiftIso
#print axioms AlgebraicGeometry.twistHypercohomologySingleFunctorObjIso
#print axioms AlgebraicGeometry.twistHypercohomologySingleFunctorObjIsoCohomologyOverField
#print axioms AlgebraicGeometry.isZero_twistHypercohomology_singleFunctor_obj
#print axioms AlgebraicGeometry.isBigO_finrank_derivedCohomologyOverField_tensorPow
-- Regularity and perfectness, [GL26b] Example 2.1 (`FourierMukai/Perfectness/Regular.lean`,
-- `FourierMukai/Perfectness/AffineGenerator.lean`)
#print axioms RelativeFM.Spaces.Perfectness.perf_le_triangEnvelope_structureObj
#print axioms RelativeFM.Spaces.Perfectness.triangEnvelope_structureObj_eq_perf
#print axioms RelativeFM.Spaces.Perfectness.isRegularRing_of_isRegularSpace
#print axioms RelativeFM.Spaces.Perfectness.isPerfect_chartSections
#print axioms RelativeFM.Spaces.Perfectness.perf_pull_of_isPerfect_chartSections
#print axioms RelativeFM.Spaces.Perfectness.dbCoh_le_perf_of_isRegularSpace
#print axioms RelativeFM.Spaces.Perfectness.triangEnvelope_structureObj_eq_dbCoh
#print axioms RelativeFM.Spaces.Perfectness.triangEnvelope_structureObj_eq_dbCoh_yonedaSpace
-- The homology sequences of one adjoined variable ([Avr98, Remarks 6.1.5, 6.1.6])
#print axioms DividedPowers.TateResolution.gradeHomology_mk_eq_zero_iff
#print axioms DividedPowers.TateResolution.gradeHomologyMap
#print axioms DividedPowers.TateResolution.gradeHomologyMulLeft
#print axioms DividedPowers.TateResolution.OddVariableExtension.range_gradeHomologyMulLeft_eq_ker_homologyMap
#print axioms DividedPowers.TateResolution.IsShortExactPair.shortExact
#print axioms DividedPowers.TateResolution.IsQuasiIso.adjoinOneMap
#print axioms DividedPowers.TateResolution.isQuasiIso_adjoinOneToQuotient
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_koszulExtension_baseChange
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_baseChange_exteriorAlgebra
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_adjoinEvenVariables_baseChange
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_ringHom_cycleSubring_baseChange
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.cycles_adjoinEvenVariables_le_boundaries
#print axioms DividedPowers.TateResolution.IsQuasiIso.exists_ringHom_cycleSubring
#print axioms DividedPowers.TateResolution.IsShortExactPair.connecting_mk
#print axioms DividedPowers.TateResolution.IsShortExactPair.exact_homologyMap
#print axioms DividedPowers.TateResolution.IsShortExactPair.exact_homologyMap_connecting
#print axioms DividedPowers.TateResolution.IsShortExactPair.exact_connecting_homologyMap
#print axioms DividedPowers.TateResolution.OddVariableExtension.isShortExactPair
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.isShortExactPair
#print axioms DividedPowers.TateResolution.OddVariableExtension.range_homologyMap_eq_ker_homologyCoeff
#print axioms DividedPowers.TateResolution.OddVariableExtension.range_homologyCoeff_eq_ker_gradeHomologyMulLeft
#print axioms DividedPowers.TateResolution.OddVariableExtension.homologyMap_injective_of_lt
#print axioms DividedPowers.TateResolution.OddVariableExtension.homologyMap_surjective_of_le
#print axioms DividedPowers.TateResolution.OddVariableExtension.homologyMap_surjective_of_gradeHomologyMulLeft_injective
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.range_homologyMap_eq_ker_homologyShift
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.range_homologyShift_eq_ker_homologyConnecting
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.range_homologyConnecting_eq_ker_homologyMap
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyConnecting_homologyMap
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyMap_injective_of_lt
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyMap_surjective_of_le
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.ker_homologyMap_eq_range_gradeHomologyMulLeft
-- The resolution given by a tower killing prescribed cycles ([Avr98, Construction 6.3.1])
#print axioms DividedPowers.TateResolution.exists_cycleTowerDifferential_eq_of_isHomologyGenerated
#print axioms DividedPowers.TateResolution.exists_resolution_cycleTower
#print axioms DividedPowers.TateResolution.exists_resolution_cycleTower_of_isIrredundant
#print axioms DividedPowers.TateResolution.exists_resolution_cycleTowerStageOfState
#print axioms DividedPowers.TateResolution.isAcyclicClosure_cycleTowerResolution
#print axioms DividedPowers.TateResolution.Resolution.isAcyclicClosure_iff
#print axioms DividedPowers.TateResolution.map_differential_eq_zero_of_mem_finiteVariableStage
#print axioms DividedPowers.TateResolution.span_range_algebraMap_eq_ker_emptyPresentation
#print axioms DividedPowers.TateResolution.TateDatum.boundaries_tateDatumOfZeroDifferential
#print axioms DividedPowers.TateResolution.gradedDividedPowerPolynomialOfMappingProperty_generator
#print axioms Koszul.exists_eq_sum_ι_mul_of_span_eq_top
-- The Tate resolution of a quotient by a regular sequence ([Avr98, Corollary 6.1.9])
#print axioms DividedPowers.TateResolution.exists_resolution_of_isRegular
#print axioms DividedPowers.TateResolution.TateStageData.cycles_tateStepDatum_le_boundaries_of_adjoinEvenVariables
#print axioms DividedPowers.TateResolution.cycles_adjoinEvenVariables_koszulRelationBase_le_boundaries
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isQuasiIso_koszulAugmentation
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_algHom_adjoinEvenVariables
#print axioms DividedPowers.TateResolution.exists_algHom_oddVariableExtension_of_isSetVariableExtension
#print axioms DividedPowers.TateResolution.TateDatum.exists_sub_adjoinCycle_mem_range
#print axioms DividedPowers.TateResolution.TateDatum.adjoinCycle_mem_range_iff
#print axioms DividedPowers.TateResolution.TateDatum.exists_sub_adjoinCycles_mem_range
#print axioms DividedPowers.TateResolution.TateDatum.adjoinCycles_mem_range_iff
#print axioms DividedPowers.TateResolution.TateDatum.exists_sub_adjoinAllCycles_mem_range
#print axioms DividedPowers.TateResolution.TateDatum.adjoinAllCycles_mem_range_iff
#print axioms DividedPowers.TateResolution.TateDatum.iSup_classIdeal
#print axioms DividedPowers.TateResolution.TateDatum.isRegularClassSequence_iff_isRegularCycleSequence
#print axioms DividedPowers.TateResolution.IsQuasiIso.isRegularCycleSequence_iff
#print axioms DividedPowers.TateResolution.isHomologyGeneratedFrom_iff
#print axioms DividedPowers.TateResolution.isCompatibleWithDifferential_evenPolynomialDifferential
-- Acyclic closures of the residue field ([Avr98, Construction 6.3.1])
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_of_span_range_eq_ker
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_residueField
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_residueField_of_span_eq_maximalIdeal
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_residueField_of_linearIndependent
#print axioms DividedPowers.TateResolution.Resolution.map_differential_degreeStage_sup_eq_cycles
#print axioms DividedPowers.TateResolution.Resolution.grade_zero_mul_span_differential_generator_eq
#print axioms DividedPowers.TateResolution.NonVacuity.isQuasiIso_id
#print axioms DividedPowers.TateResolution.NonVacuity.exteriorUnder
#print axioms DividedPowers.TateResolution.NonVacuity.isRegularClassSequence_exteriorCycle
-- Modules of finite projective dimension at the associated primes ([Avr98, Proposition 1.2.7])
#print axioms Module.free_localizedModule_of_mem_associatedPrimes
#print axioms IsLocalRing.bettiNumber_eq_finrank_of_range_le_smul_top
#print axioms Module.sum_neg_one_pow_mul_bettiNumber_eq_rankAtStalk
#print axioms Module.annihilator_eq_bot_or_exists_mem_nonZeroDivisors
#print axioms Module.sum_neg_one_pow_mul_bettiNumber_nonneg_and_eq_zero_iff
-- Betti numbers and Poincaré series of the residue field of a regular local ring and of a
-- hypersurface (`FourierMukai/ForStacks/RingTheory/LocalRing/BettiNumberRegular.lean`,
-- `FourierMukai/ForStacks/RingTheory/LocalRing/BettiNumberHypersurface.lean`,
-- `FourierMukai/ForStacks/RingTheory/DividedPowers/TateResolutionHomotopy.lean`)
#print axioms Koszul.length_ext_residueField
#print axioms IsLocalRing.bettiNumber_residueField_of_isRegularLocalRing
#print axioms IsLocalRing.poincareSeries_residueField_of_isRegularLocalRing
#print axioms DividedPowers.TateResolution.Resolution.differentialAt_mulLeftAt_succ
#print axioms DividedPowers.TateResolution.Resolution.exists_mem_smul_grade_one_differential_eq
#print axioms IsLocalRing.poincareSeries_residueField_mul_one_sub_sq
#print axioms IsLocalRing.poincareSeries_residueField_mul_one_sub_sq_pow

/-! The hypotheses of the homology sequences of one variable are satisfiable: the sequences hold
for the differentials of Stacks, Tag 09PM. -/

section VariableHomologySequence

open DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] (dA : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 dA] (d : ℕ) (z : A) (hz : z ∈ 𝒜 d) (hdz : dA z = 0)

example (hd : Even d) (n : ℕ) :
    haveI := oddExtensionDifferential_isDGA 𝒜 dA (d + 1) d.succ_pos hd.add_one z hz hdz
    LinearMap.range (OddVariableExtension.homologyCoeff 𝒜 dA d
        (oddExtensionDifferential 𝒜 dA (d + 1) z)
        (oddExtensionDifferential_inclusion 𝒜 dA (d + 1) z) n) =
      LinearMap.ker (gradeHomologyMulLeft 𝒜 dA z hz hdz n) :=
  haveI := oddExtensionDifferential_isDGA 𝒜 dA (d + 1) d.succ_pos hd.add_one z hz hdz
  OddVariableExtension.range_homologyCoeff_eq_ker_gradeHomologyMulLeft 𝒜 dA d _ _ z hz hdz
    (oddExtensionDifferential_generator 𝒜 dA (d + 1) z) n

example (hd : Odd d) (n : ℕ) :
    LinearMap.range (EvenVariableAlgebra.homologyConnecting 𝒜 dA d z hz hdz hd n) =
      LinearMap.ker (EvenVariableAlgebra.homologyMap 𝒜 dA d z (d + n)) :=
  EvenVariableAlgebra.range_homologyConnecting_eq_ker_homologyMap 𝒜 dA d z hz hdz hd n

end VariableHomologySequence
-- The twists of the sheaf of a graded module on the relative Proj: tensor products of modules,
-- glueing of morphisms, [Stacks, Tag 01MT] on the charts, and `ℳ(m)~ ≅ ℳ~ ⊗ 𝒪(1)^{⊗m}`
#print axioms Stacks.RelativeVeryAmple.localApp_restrictTensorModulesHom
#print axioms Stacks.RelativeVeryAmple.nonempty_iso_tensorModules_tensorPowModule
#print axioms Stacks.AlgebraicGeometry.ModuleHomGlue.isIso_glueHom
#print axioms Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_moduleTwistHomOfBijective
#print axioms Stacks.RelativeProj.Situation.isInvertibleModule_twistSheaf
#print axioms Stacks.RelativeProj.Situation.isIso_moduleSheafTwistHom
#print axioms Stacks.RelativeProj.Situation.nonempty_moduleSheaf_shift_iso
-- Sections of a graded module of finite type over an affine open
#print axioms SheafOfModules.GradedModule.Generates.combinationHom_surjective
#print axioms Stacks.RelativeProj.Situation.exists_affineOpen_finite_sectionModule
-- Coherence of the sheaf of a graded module of finite type on the relative Proj
#print axioms Stacks.RelativeProj.Situation.isCoherent_moduleSheaf
#print axioms Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.exists_epi_sigma_twist
#print axioms Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.isFiniteType_associatedModuleSheafFunctor_obj
#print axioms LocalCompleteIntersection.hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing
#print axioms LocalCompleteIntersection.exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq
#print axioms LocalCompleteIntersection.poincareSeries_residueField_mul_one_sub_sq_pow_eq
#print axioms LocalCompleteIntersection.bettiNumber_residueField_eq_sum
#print axioms LocalCompleteIntersection.complexity_residueField
#print axioms SheafOfModules.GradedModule.isFiniteType_iff_forall_exists_isAffineOpen_generates
#print axioms AlgebraicGeometry.Scheme.Modules.isCoherent_symmetricAlgebra_piece
#print axioms SheafOfModules.GradedModule.shiftedRegularHomApp
#print axioms SheafOfModules.GradedModule.shiftedRegularHomApp_apply
#print axioms SheafOfModules.GradedModule.shiftedRegularHomApp_naturality
#print axioms SheafOfModules.GradedModule.shiftedRegularHomApp_smul
#print axioms SheafOfModules.GradedModule.shiftedRegularHom
#print axioms SheafOfModules.GradedModule.shiftedOne
#print axioms SheafOfModules.GradedModule.sectionOfShiftedRegularHom
#print axioms SheafOfModules.GradedModule.shiftedRegularHom_sectionOfShiftedRegularHom
#print axioms SheafOfModules.GradedModule.epi_of_epi_app
#print axioms SheafOfModules.GradedModule.epi_iff_forall_epi_app
#print axioms SheafOfModules.GradedModule.shiftedRegularSumHom
#print axioms SheafOfModules.GradedModule.shiftedRegularSumHom_app_apply
#print axioms SheafOfModules.GradedModule.shiftedRegularSumHom_app_ι_apply
#print axioms SheafOfModules.GradedModule.exists_shiftedRegularSumHom_app_eq_iff
#print axioms SheafOfModules.GradedModule.epi_shiftedRegularSumHom_iff
#print axioms SheafOfModules.GradedModule.shiftedRegularHomApp_over
#print axioms SheafOfModules.GradedModule.epi_shiftedRegularSumHom_over_iff
#print axioms SheafOfModules.GradedModule.exists_generates_iff_exists_epi
#print axioms SheafOfModules.GradedModule.isFiniteType_iff_forall_exists_isAffineOpen_epi
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation.map_mul_leftSMul
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation.ext_of_generator
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.partialDerivative_mul
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.existsUnique_isGammaDerivation
#print axioms DifferentialGradedModule.IsSemiFree.homotopic_zero_of_acyclic
#print axioms DifferentialGradedModule.IsSemiFree.exists_comp_eq
#print axioms DifferentialGradedModule.IsSemiFree.homotopic_of_comp_eq
#print axioms DifferentialGradedModule.IsSemiFree.bijective_comp_of_quasiIso
#print axioms DifferentialGradedModule.Hom.exists_d_eq_of_surjective_of_quasiIso
#print axioms DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_eq
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.isGammaDerivation_universalGammaDerivation
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.gammaDifferentialsEquiv_d_universalGammaDerivation
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.gammaDifferentialsEquiv_d_leftSMul
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.isSemiFree_gammaDifferentials
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation.map_monomial
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.homogeneousMapEquivGammaDerivations
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.homogeneousMapEquivGammaDerivations_symm_apply_sum
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.homogeneousMapEquivGammaDerivations_leftSMul
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.compUniversalGammaDerivation_homogeneousMapDifferential
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.compUniversalGammaDerivation_compHomogeneousMap
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_eq
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_sub_eq_differential
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_eq_differential
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.gammaDifferentialsTensorEquiv
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.bijective_compGammaIndecomposablesMk
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_sub_eq_differential_of_gammaIndecomposablesMk
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk_of_generator
#print axioms DividedPowers.TateResolution.quasiIso_zerothHomologyAugmentation
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.variableCoeffs_monomial_mul
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.variableCoeffs_d_sub_sum_mem
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.d_mem_decomposables
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_self_of_chain
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_self_generator
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_self_sub_eq_differential
#print axioms DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_sub_eq_differential
#print axioms DifferentialGradedModule.IsSemiFree.exists_homogeneousMapDifferential_eq
#print axioms DifferentialGraded.LeftModule.IsSemiFree.quasiIso_tensorMapRight
#print axioms DifferentialGraded.LeftModule.barD_barContraction
#print axioms DifferentialGraded.LeftModule.isSemiFree_bar
#print axioms DifferentialGraded.LeftModule.tensorMapRight_tensorBarIso_hom
#print axioms DifferentialGraded.LeftModule.barD'_resolutionWord
#print axioms DifferentialGraded.LeftModule.barD''_resolutionWord
#print axioms DifferentialGraded.LeftModule.resolution_exact
#print axioms DifferentialGraded.LeftModule.shamash_exact
#print axioms IsLocalRing.length_ext_residueField_quotient_span_singleton
#print axioms IsLocalRing.length_ext_residueField_quotient_span_singleton_of_mem_sq
#print axioms IsLocalRing.bettiNumber_residueField_quotient_span_singleton
