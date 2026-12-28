/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiFull

/-!
# Axiom audit of the modules of `FourierMukaiFull` on local algebra

The `#print axioms` lines of the declarations of the modules of `FourierMukaiFull.lean` on
supports, cohomology growth, divided power algebras, minimal resolutions, suprema of complexes,
regularity and perfectness; each must report only `propext`,
`Classical.choice` and `Quot.sound`.  It needs the full AxiomMath build.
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
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_iff_derivedSupp_eq_empty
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
#print axioms
    AlgebraicGeometry.Scheme.isCompleteIntersection_stalk_iff_exists_isGlobalCompleteIntersection_away
#print axioms
    AlgebraicGeometry.Scheme.isCompleteIntersection_stalk_of_isLocalCompleteIntersection_sections
#print axioms
    AlgebraicGeometry.Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver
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
#print axioms AlgebraicGeometry.finrank_cohomologyOverField_X₁_zero_le_of_shortExact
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
#print axioms AlgebraicGeometry.finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow
#print axioms FourierMukai.Perfectness.perf_le_triangEnvelope_structureObj
#print axioms FourierMukai.Perfectness.triangEnvelope_structureObj_eq_perf
#print axioms FourierMukai.Perfectness.isRegularRing_of_isRegularSpace
#print axioms FourierMukai.Perfectness.isPerfect_chartSections
#print axioms FourierMukai.Perfectness.perf_pull_of_isPerfect_chartSections
#print axioms FourierMukai.Perfectness.dbCoh_le_perf_of_isRegularSpace
#print axioms FourierMukai.Perfectness.triangEnvelope_structureObj_eq_dbCoh
#print axioms FourierMukai.Perfectness.triangEnvelope_structureObj_eq_dbCoh_yonedaSpace
-- The homology sequences of one adjoined variable ([Avr98, Remarks 6.1.5, 6.1.6])
#print axioms DividedPowers.TateResolution.gradeHomology_mk_eq_zero_iff
#print axioms DividedPowers.TateResolution.gradeHomologyMap
#print axioms DividedPowers.TateResolution.gradeHomologyMulLeft
#print axioms
    DividedPowers.TateResolution.OddVariableExtension.range_gradeHomologyMulLeft_eq_ker_homologyMap
#print axioms DividedPowers.TateResolution.IsShortExactPair.shortExact
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_koszulExtension_baseChange
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_baseChange_exteriorAlgebra
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_adjoinEvenVariables_baseChange
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.exists_ringHom_cycleSubring_baseChange
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.cycles_adjoinEvenVariables_le_boundaries
#print axioms DividedPowers.TateResolution.IsQuasiIso.exists_ringHom_cycleSubring
#print axioms DividedPowers.TateResolution.IsShortExactPair.connecting_mk
#print axioms DividedPowers.TateResolution.IsShortExactPair.exact_homologyMap
#print axioms DividedPowers.TateResolution.IsShortExactPair.exact_homologyMap_connecting
#print axioms DividedPowers.TateResolution.IsShortExactPair.exact_connecting_homologyMap
#print axioms DividedPowers.TateResolution.OddVariableExtension.isShortExactPair
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.isShortExactPair
#print axioms
    DividedPowers.TateResolution.OddVariableExtension.range_homologyMap_eq_ker_homologyCoeff
#print axioms
    DividedPowers.TateResolution.OddVariableExtension.range_homologyCoeff_eq_ker_gradeHomologyMulLeft
#print axioms DividedPowers.TateResolution.OddVariableExtension.homologyMap_injective_of_lt
#print axioms DividedPowers.TateResolution.OddVariableExtension.homologyMap_surjective_of_le
#print axioms
    DividedPowers.TateResolution.OddVariableExtension.homologyMap_surjective_of_gradeHomologyMulLeft_injective
#print axioms
    DividedPowers.TateResolution.EvenVariableAlgebra.range_homologyMap_eq_ker_homologyShift
#print axioms
    DividedPowers.TateResolution.EvenVariableAlgebra.range_homologyShift_eq_ker_homologyConnecting
#print axioms
    DividedPowers.TateResolution.EvenVariableAlgebra.range_homologyConnecting_eq_ker_homologyMap
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyConnecting_homologyMap
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyMap_injective_of_lt
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyMap_surjective_of_le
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
#print axioms
    DividedPowers.TateResolution.TateStageData.cycles_tateStepDatum_le_boundaries_of_adjoinEvenVariables
#print axioms
    DividedPowers.TateResolution.cycles_adjoinEvenVariables_koszulRelationBase_le_boundaries
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isQuasiIso_koszulAugmentation
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_algHom_adjoinEvenVariables
#print axioms
    DividedPowers.TateResolution.exists_algHom_oddVariableExtension_of_isSetVariableExtension
#print axioms DividedPowers.TateResolution.IsQuasiIso.isRegularCycleSequence_iff
#print axioms DividedPowers.TateResolution.isHomologyGeneratedFrom_iff
#print axioms DividedPowers.TateResolution.isCompatibleWithDifferential_evenPolynomialDifferential
-- Acyclic closures of the residue field ([Avr98, Construction 6.3.1])
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_of_span_range_eq_ker
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_residueField
#print axioms
    DividedPowers.TateResolution.exists_isAcyclicClosure_residueField_of_span_eq_maximalIdeal
#print axioms DividedPowers.TateResolution.exists_isAcyclicClosure_residueField_of_linearIndependent
#print axioms DividedPowers.TateResolution.Resolution.map_differential_degreeStage_sup_eq_cycles
#print axioms DividedPowers.TateResolution.Resolution.grade_zero_mul_span_differential_generator_eq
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
#print axioms
    Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.isFiniteType_associatedModuleSheafFunctor_obj
#print axioms
    LocalCompleteIntersection.hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing
#print axioms
    LocalCompleteIntersection.exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq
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
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation.map_mul_leftSMul
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation.ext_of_generator
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.partialDerivative_mul
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.existsUnique_isGammaDerivation
#print axioms DifferentialGradedModule.IsSemiFree.homotopic_zero_of_acyclic
#print axioms DifferentialGradedModule.IsSemiFree.exists_comp_eq
#print axioms DifferentialGradedModule.IsSemiFree.homotopic_of_comp_eq
#print axioms DifferentialGradedModule.IsSemiFree.bijective_comp_of_quasiIso
#print axioms DifferentialGradedModule.Hom.exists_d_eq_of_surjective_of_quasiIso
#print axioms DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_eq
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.isGammaDerivation_universalGammaDerivation
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.gammaDifferentialsEquiv_d_universalGammaDerivation
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.gammaDifferentialsEquiv_d_leftSMul
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.isSemiFree_gammaDifferentials
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation.map_monomial
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.homogeneousMapEquivGammaDerivations
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.homogeneousMapEquivGammaDerivations_symm_apply_sum
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.homogeneousMapEquivGammaDerivations_leftSMul
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.compUniversalGammaDerivation_homogeneousMapDifferential
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.compUniversalGammaDerivation_compHomogeneousMap
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_eq
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_sub_eq_differential
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_eq_differential
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.gammaDifferentialsTensorEquiv
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.bijective_compGammaIndecomposablesMk
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_sub_eq_differential_of_gammaIndecomposablesMk
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk_of_generator
#print axioms DividedPowers.TateResolution.quasiIso_zerothHomologyAugmentation
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.variableCoeffs_monomial_mul
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.variableCoeffs_d_sub_sum_mem
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.d_mem_decomposables
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_self_of_chain
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_self_generator
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isGammaDerivation_self_sub_eq_differential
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
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_forall_isGammaDerivation_dual_generator
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.iterateDual_monomial_self
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.iterateDual_monomial_of_lt
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.d_mem_idealSubmodule_of_variableCoeffs_mem
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.forall_d_generator_ne_iff_variableCoeffs_mem
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_d_eq_pow_of_mem_stage
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsStageDerivation.exists_insert_iff
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.d_mem_idealSubmodule_maximalIdeal
#print axioms
    DividedPowers.TateResolution.Resolution.IsAcyclicClosure.differential_mem_idealSubmodule
#print axioms DividedPowers.TateResolution.Resolution.exists_isMinimal_residueField
#print axioms DividedPowers.TateResolution.Resolution.X_pow_dvd_poincareSeries_sub_of_isMinimal
#print axioms IsLocalRing.isRegularLocalRing_of_isH1Regular
#print axioms IsLocalRing.monotone_bettiNumber_residueField
-- The homology sequences of one adjoined variable ([Avr98, Remarks 6.1.5, 6.1.6])
-- Tensor products of quasi-isomorphisms with complexes of projective modules
#print axioms DifferentialGraded.isQuasiIsomorphism_rightComplexHom
#print axioms DifferentialGraded.IsGradeQuasiIso.mapRange_complexCoords
#print axioms DifferentialGraded.mem_tensorGrade_iff
#print axioms DifferentialGraded.IsGradeQuasiIso.of_retract
#print axioms DifferentialGraded.IsGradeQuasiIso.rTensor_basisGrade
#print axioms DifferentialGraded.exists_retract_basisGrade
#print axioms DifferentialGraded.IsGradeQuasiIso.rTensor
#print axioms DifferentialGraded.IsGradeQuasiIso.isQuasiIso
-- The induced quasi-isomorphisms and the homology of the resolution ([Avr98, Theorem 6.1.8])
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.koszulExtensionOfTensor_bijective
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.koszulExtensionOfExteriorTensor_bijective
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.koszulExtensionOfTensor_differential
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.koszulExtensionOfExteriorTensor_differential
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.exists_ringHom_koszulExtension
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinCycles_ofFn
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularSequence_ofFn
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.exists_sub_adjoinEvenVariablesHom_mem_boundaries
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_koszulExtension_exteriorAlgebra
-- The resolution given by a tower killing prescribed cycles ([Avr98, Construction 6.3.1])
-- The Tate resolution of a quotient by a regular sequence ([Avr98, Corollary 6.1.9])
-- Acyclic closures of the residue field ([Avr98, Construction 6.3.1])
-- Modules of finite projective dimension at the associated primes ([Avr98, Proposition 1.2.7])
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_forall_exact_stage_of_insert
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_even_varDegree_of_odd
#print axioms Module.projectiveDimension_ne_top_of_isZero_tor_residueField
#print axioms DividedPowers.TateResolution.Resolution.torIsoHomologyBaseChange
#print axioms IsLocalRing.deviation_nonneg
#print axioms LocalCompleteIntersection.deviation_eq_zero_of_isCompleteIntersectionRing
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.mem_adjoin_iff_exists_mem_stage
#print axioms DividedPowers.TateResolution.Resolution.isAcyclicClosure_iff_variableCoeffs_eq_zero
#print axioms
    DividedPowers.TateResolution.Resolution.IsAcyclicClosure.differential_mem_maximalIdeal_smul_top
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.rankSeries_fiber
#print axioms DividedPowers.TateResolution.Resolution.IsAcyclicClosure.finite_even_and_card_le
#print axioms DividedPowers.TateResolution.Resolution.IsAcyclicClosure.finite_of_hasPolynomialGrowth
#print axioms DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_isCoefficientChange
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.exists_forall_exact_stage_of_finite
#print axioms DividedPowers.TateResolution.Resolution.exists_forall_isZero_tor_of_finite
#print axioms
    LocalCompleteIntersection.isCompleteIntersectionRing_of_hasPolynomialGrowth_bettiNumber
#print axioms
    LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber
#print axioms
    LocalCompleteIntersection.GrowthCriterion.isCompleteIntersectionRing_quotient_span_singleton
#print axioms LocalCompleteIntersection.GrowthCriterion.not_isCompleteIntersectionRing_quotient_sq
#print axioms
    LocalCompleteIntersection.GrowthCriterion.exists_not_isCompleteIntersectionRing_mvPowerSeries
#print axioms Koszul.h1QuotientEquiv_h1Map
#print axioms Koszul.mem_maximalIdeal_of_sum_mem_relSpan
#print axioms
    DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsCoefficientChange.baseChangeHom_injective
#print axioms DividedPowers.TateResolution.Resolution.IsAcyclicClosure.deviation_eq
#print axioms
    DividedPowers.TateResolution.Resolution.IsAcyclicClosure.finite_iff_eventually_deviation_eq_zero
#print axioms IsLocalRing.length_tor_residueField_residueField_eq_bettiNumber
#print axioms LocalCompleteIntersection.span_toH1_eq_top_and_independent
#print axioms LocalCompleteIntersection.exists_isAcyclicClosure_extending
#print axioms LocalCompleteIntersection.isCompleteIntersectionRing_of_deviation_eq_zero
#print axioms IsLocalRing.deviation_of_isRegularLocalRing
#print axioms LocalCompleteIntersection.Deviations.sq_eq_bot_and_spanFinrank_eq_two
#print axioms IsLocalRing.deviation_eq_add_of_ker_eq_span_singleton
-- Regular sequences of classes of any differential graded algebra ([Avr98, Proposition 6.1.7])
#print axioms CochainComplex.pageClass_eq_zero_iff
#print axioms CochainComplex.mem_pageBoundaries_iff_of_isStableFrom
#print axioms CochainComplex.exists_add_eq_of_forall_pageCycles_le
#print axioms CochainComplex.mem_pageBoundaries_of_forall_le
#print axioms CochainComplex.pageEquiv
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.secondPageZeroEquiv
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.secondPageEquiv
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.isZero_secondPage
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.pageEquivSecondPage
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyQuotientMap_bijective
#print axioms DividedPowers.TateResolution.EvenVariableAlgebra.homologyQuotientMap_exact
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularClass_of_surjective
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.Under.nonempty_chainEquiv_adjoinList_of_perm
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularSequence.quotientHomologyMap_bijective
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularInfiniteSequence.quotientSequenceHomologyMap_bijective
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.homologyMap_adjoinCycles_surjective_of_bijective
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.homologyMap_adjoinSequence_surjective_of_bijective
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularSequence_singleton_tfae
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularSequence_tfae_of_pos
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularInfiniteSequence_tfae_of_pos
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularSequence_tfae_of_isNoetherian
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.isRegularInfiniteSequence_tfae_of_isNoetherian
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularSequence.perm_of_pos
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularSequence.perm_of_isNoetherian
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularInfiniteSequence.comp_injective_of_pos
#print axioms
    DividedPowers.TateResolution.StrictCommDGAlgebra.IsRegularInfiniteSequence.comp_injective_of_isNoetherian
#print axioms DividedPowers.TateResolution.StrictCommDGAlgebra.classIdeal_zero_ne_top
-- The top degree of a derived tensor product over a local ring ([Lan26k, Lemma 3.2])
#print axioms CochainComplex.DerivedTensor.sup_derivedTensor

-- Quasi-excellent algebraic spaces are J-2 (`FourierMukai/AlgebraicSpace/QuasiExcellentJ2.lean`)
#print axioms FourierMukai.AlgebraicSpace.IsQuasiExcellentSpace.isJ2
#print axioms FourierMukai.AlgebraicSpace.isJ2_of_isLocallyOfFinitePresentationHom
-- Local rings of schemes étale over a field; finite field extensions as algebraic spaces
#print axioms AlgebraicGeometry.exists_specStalk_iso_of_etale_over_field
#print axioms FourierMukai.AlgebraicSpace.isQuasiExcellentSpace_fieldSpace
#print axioms FourierMukai.AlgebraicSpace.isEtale_extensionHom
-- Singularity categories (`FourierMukai/SingularityCategory/`)
#print axioms FourierMukai.SingularityCategory.isTriangulated_dsgMap
#print axioms FourierMukai.SingularityCategory.trW_perfDbCoh_iff
#print axioms FourierMukai.SingularityCategory.isFullyFaithfulOnDsg_iff
#print axioms FourierMukai.SingularityCategory.isEquivalenceOnDsg_iff
#print axioms FourierMukai.SingularityCategory.nonempty_transformSg_adjunction
#print axioms FourierMukai.SingularityCategory.full_and_faithful_transformSg_iff
#print axioms FourierMukai.SingularityCategory.full_and_faithful_symmTransformSg_iff
#print axioms FourierMukai.SingularityCategory.full_and_faithful_transformSg_iff_trW_unit_app
#print axioms FourierMukai.SingularityCategory.full_and_faithful_symmTransformSg_iff_trW_counit_app
#print axioms FourierMukai.SingularityCategory.exists_adjunction_trW_unit_app_iff
#print axioms FourierMukai.SingularityCategory.full_and_faithful_fibreTransformSg_iff
#print axioms FourierMukai.SingularityCategory.full_and_faithful_symmFibreTransformSg_iff
#print axioms FourierMukai.SingularityCategory.isEquivalence_fibreTransformSg_iff
#print axioms AlgebraicGeometry.Space.isIntegralSpace_iff_of_isNoetherian
#print axioms FourierMukai.AlgebraicSpace.EtaleGerm.nonempty
#print axioms
    FourierMukai.AlgebraicSpace.EtaleGerm.isQuasiExcellentScheme_and_isQuasiExcellent_stalk
#print axioms FourierMukai.AlgebraicSpace.EtaleGerm.isQuasiAffineHom_localHom
#print axioms FourierMukai.AlgebraicSpace.EtaleGerm.exists_isAffine_localHom_eq
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_baseChangeKernel_localHom
#print axioms
    FourierMukai.SingularityCategory.nonempty_spanTransform_baseChangeKernel_rightAdjointKernel_iso
#print axioms FourierMukai.SingularityCategory.exists_dbCoh_nonempty_retract_pull_fst_localHom
#print axioms FourierMukai.SingularityCategory.trW_pull_fst_localHom
#print axioms FourierMukai.BaseChange.rightAdjointObjIso
#print axioms FourierMukai.SingularityCategory.mem_fullyFaithfulLocus_iff
#print axioms FourierMukai.SingularityCategory.mem_equivalenceLocus_iff
#print axioms FourierMukai.SingularityCategory.mem_fullyFaithfulLocus_iff_forall
#print axioms FourierMukai.SingularityCategory.mem_equivalenceLocus_iff_forall
#print axioms FourierMukai.SingularityCategory.perf_pull_fst_localHom_iff
#print axioms FourierMukai.SingularityCategory.compl_fullyFaithfulLocus_eq
#print axioms FourierMukai.SingularityCategory.mem_image_compl_boundedFibreLocus_iff
#print axioms FourierMukai.SingularityCategory.compl_equivalenceLocus_eq
#print axioms FourierMukai.SingularityCategory.isOpen_fullyFaithfulLocus
#print axioms FourierMukai.SingularityCategory.isOpen_equivalenceLocus
#print axioms FourierMukai.SingularityCategory.tfae_full_and_faithful_transformSg
#print axioms FourierMukai.SingularityCategory.tfae_isEquivalence_transformSg
#print axioms FourierMukai.BaseChange.nonempty_pull_rightAdjointKernel_iso
#print axioms FourierMukai.BaseChange.isRelPerfOver_rightAdjointKernel_baseChange
#print axioms FourierMukai.SingularityCategory.fibreTransformSg_comp_iff
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_baseChange_of_isEtale
#print axioms FourierMukai.SingularityCategory.exists_triangEnvelope_singleton_eq_of_isProperHom
#print axioms
    FourierMukai.SingularityCategory.forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus
#print axioms FourierMukai.SingularityCategory.forall_germ_isEquivalence_iff_mem_equivalenceLocus
#print axioms FourierMukai.SingularityCategory.isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace
#print axioms FourierMukai.SingularityCategory.isOpen_equivalenceLocus_of_isQuasiExcellentSpace
#print axioms
    FourierMukai.SingularityCategory.tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace
#print axioms
    FourierMukai.SingularityCategory.tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace
#print axioms FourierMukai.SingularityCategory.preimage_fullyFaithfulLocus_eq
#print axioms FourierMukai.SingularityCategory.preimage_equivalenceLocus_eq
#print axioms FourierMukai.SingularityCategory.fibreTransformSg_iso_comp_iff
#print axioms FourierMukai.SingularityCategory.exists_localSpace_iso_extensionSpace
#print axioms FourierMukai.SingularityCategory.tfae_full_and_faithful_transformSg_extension
#print axioms FourierMukai.SingularityCategory.tfae_isEquivalence_transformSg_extension
-- Perfectness on the closed fibre (`FourierMukai/Perfectness/ClosedFibre.lean`)
#print axioms FourierMukai.Perfectness.perf_iff_perf_pull_of_isClosedMap
#print axioms FourierMukai.Perfectness.perf_iff_perf_pull_closedFibre
#print axioms FourierMukai.Perfectness.perf_pull_fst_of_commonPoint
-- Proper morphisms of finite tor-dimension are quasi-perfect
-- (`FourierMukai/RelativelyPerfect/ProperFiniteTorDimension.lean`)
#print axioms FourierMukai.RelativelyPerfect.isQuasiPerfectHom_of_isProperHom
-- The pointwise supremum of a complex on an algebraic space ([Lan26k, 3.5 to 3.7])
#print axioms FourierMukai.AlgebraicSpace.isZero_cohomologyStalk_pull_iff_of_isFlat
#print axioms FourierMukai.AlgebraicSpace.mem_cohomologyDegrees_iff
#print axioms FourierMukai.AlgebraicSpace.isGreatest_supAt
#print axioms FourierMukai.AlgebraicSpace.supAt_pull_of_isFlat
#print axioms FourierMukai.AlgebraicSpace.isGreatest_sup

-- The ideal sheaf of the diagonal on singularity categories ([Lan26g, Section 7])
#print axioms FourierMukai.SingularityCategory.nonempty_dsgMap_iso_shiftFunctor
#print axioms FourierMukai.SingularityCategory.isIso_pullPushAdj_unit_app
#print axioms FourierMukai.SingularityCategory.exists_natTrans_distinguished_counit_idealSheaf
#print axioms FourierMukai.SingularityCategory.exists_distinguished_counit_idealSheaf
#print axioms FourierMukai.SingularityCategory.isZero_transformOver_idealSheaf_pull
#print axioms FourierMukai.SingularityCategory.dbCoh_idealSheaf
#print axioms FourierMukai.SingularityCategory.nonempty_transformSg_idealSheaf_iso
#print axioms FourierMukai.SingularityCategory.isEquivalence_transformSg_idealSheaf
#print axioms FourierMukai.AlgebraicSpace.ptsMap_mem_regularLocus_iff_of_isPullback
#print axioms FourierMukai.RelativelyPerfect.hasGlobalFiniteTorDimension_of_isFlatHom
#print axioms FourierMukai.AlgebraicSpace.EtaleGerm.isRegularSpace_localSpace_iff
#print axioms FourierMukai.SingularityCategory.isIso_structureUnit_snd
#print axioms FourierMukai.SingularityCategory.isRegularSpace_of_faithful_transformSg_idealSheaf
#print axioms FourierMukai.SingularityCategory.nonempty_germTransformSg_idealSheaf_iso_shiftFunctor
#print axioms FourierMukai.SingularityCategory.fullyFaithfulLocus_idealSheaf
#print axioms FourierMukai.SingularityCategory.equivalenceLocus_idealSheaf
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_of_spanTransform_preserves
#print axioms FourierMukai.SingularityCategory.perf_upperTimes_structureQcObj
#print axioms FourierMukai.SingularityCategory.perf_of_isSmoothHom
#print axioms FourierMukai.SingularityCategory.isRelPerfOver_of_perf
#print axioms FourierMukai.SingularityCategory.perf_properRightAdjointKernel
-- [GL26] Example 2.1, second claim ([Nee92, Theorem 1.1, Lemma 1.2])
#print axioms Stacks.SubcomplexEnlargement.surjective_toQuotient_f
#print axioms Stacks.SubcomplexEnlargement.quasiIso_toQuotient
#print axioms CochainComplex.adicSubmodule_le_comap
#print axioms CochainComplex.exists_quasiIso_isTorsionBySet_pow
#print axioms ModuleCat.exists_restrictScalars_iso_of_surjective
#print axioms CochainComplex.exists_d_eq_smul_of_smul_homology_eq_zero
#print axioms DerivedCategory.exists_iso_restrictScalars_of_pow
#print axioms DerivedCategory.exists_comp_eq_id_of_ne_zero
#print axioms CategoryTheory.MonoidalCategory.tensorPowMap_zero
#print axioms CategoryTheory.MonoidalCategory.tensorPowMap_succ
#print axioms CategoryTheory.ObjectProperty.trW_whiskerRight
#print axioms CategoryTheory.ObjectProperty.trW_whiskerLeft
#print axioms CategoryTheory.ObjectProperty.prop_tensorPow_tensorObj
#print axioms CategoryTheory.ObjectProperty.trW_tensorPowMap
#print axioms CategoryTheory.ObjectProperty.prop_tensorObj_of_whiskerRight_eq_zero
#print axioms CategoryTheory.ObjectProperty.prop_of_tensorPowMap_whiskerRight_eq_zero
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_tensorObj
#print axioms CategoryTheory.ObjectProperty.triangEnvelope_of_whiskerLeft_unitPowMap_eq_zero
#print axioms CategoryTheory.MonoidalCategory.unitPowMap_zero
#print axioms CategoryTheory.MonoidalCategory.unitPowMap_succ
#print axioms CategoryTheory.MonoidalCategory.exists_unitPowMap_one
#print axioms CategoryTheory.MonoidalCategory.exists_unitPowMap_succ
#print axioms CategoryTheory.MonoidalCategory.exists_unitPowMap_add
#print axioms CategoryTheory.shortExact_ideal
#print axioms CategoryTheory.injective_smul_of_mem_nonZeroDivisors
#print axioms CategoryTheory.exact_smul_factor_sup_span
#print axioms CategoryTheory.unitAction_naturality
#print axioms CategoryTheory.map_whiskerRight_unitAction
#print axioms CategoryTheory.map_whiskerRight_unitAction_self
#print axioms CategoryTheory.mem_powAnnihilator_iff
#print axioms CategoryTheory.le_powAnnihilator
#print axioms CategoryTheory.powAnnihilator_le_succ
#print axioms CategoryTheory.mul_mem_powAnnihilator
#print axioms CategoryTheory.exists_unitPowMap_add_comp_inv
#print axioms CategoryTheory.eq_zero_of_map_whiskerRight_comp
#print axioms CategoryTheory.eq_zero_of_map_whiskerLeft_comp
#print axioms CategoryTheory.eq_zero_of_forall_whiskerRight_comp
#print axioms CategoryTheory.exists_eq_comp_map_subtype
#print axioms CategoryTheory.map_subtype_tensorHom_unitAction_comp
#print axioms CategoryTheory.map_subtype_whiskerRight_unitAction
#print axioms CategoryTheory.map_smul_whiskerRight_unitAction
#print axioms CategoryTheory.powAnnihilator_mul_le
#print axioms CategoryTheory.whiskerRight_unitAction_comp_smul_eq_zero
#print axioms CategoryTheory.powAnnihilator_sup_span_le
#print axioms CategoryTheory.exists_unitPowMap_comp_map_mkQ_eq_zero
#print axioms FourierMukai.Perfectness.exists_distinguished_moduleObj
#print axioms FourierMukai.Perfectness.exists_unitPowMap_comp_moduleObj_eq_zero
#print axioms FourierMukai.Perfectness.nonempty_push_representedAffineDerivedAssociated_iso
#print axioms FourierMukai.Perfectness.isAffineHom_representedSpaceMap
#print axioms FourierMukai.Perfectness.contains_spec_top
#print axioms FourierMukai.Perfectness.representedAffineCommRingCatHom_specOverHom
#print axioms FourierMukai.Perfectness.specOverPoint_hom
#print axioms FourierMukai.Perfectness.nonempty_push_moduleObj_iso
#print axioms FourierMukai.Perfectness.comp_eq_zero_of_pull_map_eq_zero
#print axioms FourierMukai.Perfectness.moduleObj_hom_shift_eq_zero
#print axioms FourierMukai.Perfectness.contains_spec_residueField
#print axioms FourierMukai.Perfectness.isField_residueHom
#print axioms FourierMukai.Perfectness.ker_residueHom
#print axioms FourierMukai.Perfectness.exists_mul_eq_residueHom
#print axioms FourierMukai.Perfectness.exists_comp_moduleObj_smul_mkQ_eq_zero
#print axioms DerivedCategory.mem_homologyAnnihilator_iff
#print axioms DerivedCategory.exists_annihilator_le_of_homologyAnnihilator_le
#print axioms FourierMukai.Perfectness.not_isZero_extendScalars_of_homologyAnnihilator_le
#print axioms FourierMukai.Perfectness.isZero_pull_residueHom_iff
#print axioms FourierMukai.Perfectness.isNoetherianSpace_yonedaSpace
#print axioms FourierMukai.Perfectness.fgHomology_sections
#print axioms FourierMukai.Perfectness.exists_isGE_isLE_sections
#print axioms FourierMukai.Perfectness.not_isZero_pull_residueHom_of_supp_subset
#print axioms
  FourierMukai.Perfectness.triangEnvelope_of_whiskerLeft_unitPowMap_coevaluation_eq_zero
#print axioms FourierMukai.Perfectness.whiskerLeft_eq_zero_of_iso
#print axioms FourierMukai.Perfectness.perf_of_distinguished_coevaluation
#print axioms FourierMukai.Perfectness.contains_spec_quotient
#print axioms FourierMukai.Perfectness.surjective_quotientHom
#print axioms FourierMukai.Perfectness.ker_quotientHom
#print axioms FourierMukai.Perfectness.comp_unit_app_eq_zero_of_comp_moduleObj_mkQ
#print axioms FourierMukai.Perfectness.nonempty_push_iso_of_restrictScalars_iso
#print axioms FourierMukai.Perfectness.exists_iso_push_quotientHom
#print axioms FourierMukai.Perfectness.triangEnvelope_of_supp_subset
#print axioms FourierMukai.Perfectness.supp_eq_derivedFibreSupport_of_dbCoh
#print axioms FourierMukai.Perfectness.supp_subset_of_triangEnvelope
#print axioms FourierMukai.Perfectness.pointsMap_hom_pointsMap_inv
#print axioms FourierMukai.AlgebraicSpace.supp_eq_of_iso
#print axioms FourierMukai.Perfectness.supp_pull_subset
#print axioms FourierMukai.Perfectness.triangEnvelope_of_supp_subset_of_isAffineSpace
#print axioms FourierMukai.Perfectness.triangEnvelope_singleton_eq_perf_inf_dbCohSupported
#print axioms
  FourierMukai.Perfectness.triangEnvelope_singleton_eq_perf_inf_dbCohSupported_yonedaSpace
#print axioms FourierMukai.Perfectness.pull_map_eq_zero_of_comp_unit_eq_zero
#print axioms FourierMukai.Perfectness.tensor_push_map_eq_zero
#print axioms FourierMukai.Perfectness.exists_comp_eq_id_of_isField
#print axioms FourierMukai.Perfectness.pull_map_eq_zero_of_comp_coevaluation_eq_zero
#print axioms CategoryTheory.Functor.isZero_obj_of_triangEnvelope_singleton
-- Localizing subcategories of `D(R)` ([Nee92, Section 2]) and finite locally free coverings
#print axioms AlgebraicGeometry.Space.nonempty_retract_derivedModulePushforward_structureModule
#print axioms AlgebraicGeometry.Space.exists_finiteLocallyFree_openCover_lift
#print axioms CategoryTheory.Limits.initialSigmaCoconeIsColimit
#print axioms CategoryTheory.Pretriangulated.prop_of_isHomotopyColimit_of_isZero
#print axioms DerivedCategory.prop_Q_obj_colimit_of_isDirectedOrder
#print axioms Ideal.ResidueField.exists_linearEquiv_finsupp
#print axioms DerivedCategory.prop_Q_obj_of_exists_pow_smul_eq_zero
#print axioms DerivedCategory.prop_Q_obj_of_isInjectiveHull
#print axioms Stacks.SubcomplexEnlargement.prop_Q_obj_toComplex_of_directed
#print axioms Stacks.LocalCohomology.exists_pow_smul_mem_sectionsWithSupportIn
#print axioms Stacks.LocalCohomology.exists_smul_sub_mem_sectionsWithSupportIn
#print axioms Stacks.LocalCohomology.exists_mem_sectionsWithSupportIn_of_iUnion
#print axioms Stacks.SubcomplexEnlargement.prop_Q_obj_of_primePart
#print axioms DerivedCategory.isZero_tensorObj_of_forall_exists_smul_eq_zero
#print axioms DerivedCategory.exists_injective_iso_Q_obj
#print axioms DerivedCategory.prop_of_forall_residueFieldObj
#print axioms DerivedCategory.isZero_residueFieldObj_tensorObj_primePart_of_ne
#print axioms DerivedCategory.isZero_of_forall_isZero_residueFieldObj_tensorObj
#print axioms DerivedCategory.isZero_primePart_of_isZero_residueFieldObj_tensorObj
#print axioms DerivedCategory.prop_of_residueFieldObj_of_not_isZero
#print axioms CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isClosedUnderCoproducts_nat
#print axioms DerivedCategory.nonempty_sigma_homology_iso
#print axioms DerivedCategory.exists_sigma_iso_of_field
#print axioms DerivedCategory.DerivedTensor.instMonoidalLinear
#print axioms DerivedCategory.DerivedTensor.exists_restrictScalars_iso_tensorObj
#print axioms DerivedCategory.prop_tensorObj
#print axioms DerivedCategory.exists_sigma_iso_residueFieldObj_tensorObj
#print axioms DerivedCategory.isZero_tensorObj_of_residueFieldLocalizing
#print axioms DerivedCategory.residueFieldLocalizing_Q_obj
#print axioms DerivedCategory.residueFieldLocalizing_residueFieldSupport
#print axioms DerivedCategory.residueFieldSupport_residueFieldLocalizing
#print axioms DerivedCategory.exists_exactPairing_of_isPerfect
#print axioms DerivedCategory.isZero_residueFieldObj_tensorObj_iteratedSmulCone_iff
#print axioms DerivedCategory.prop_iff_forall_residueFieldObj
#print axioms DerivedCategory.isZero_tensorObj_iff_isZero_rightAdjoint_obj
#print axioms AlgebraicGeometry.Space.exists_isPullback_isOpenImmersion_of_isClosedImmersion
#print axioms
  FourierMukai.Duality.isIso_pullQc_map_upperTimesBaseChange_app_of_isSmooth
#print axioms
  FourierMukai.Duality.preservesCoproducts_pullQc_comp_upperTimes_comp_pullQc_of_isSmooth
#print axioms
  FourierMukai.Duality.preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isSmooth
-- [Nee23, Section 5]: the perfect locus, internal Homs and flat base change for the right adjoint
#print axioms StacksDraft.Perfect.isPerfect_of_projective_cokernel
#print axioms DerivedCategory.nonempty_iso_extendScalars_of_flat
#print axioms FourierMukai.Perfectness.isPerfect_extendScalars_of_projective
#print axioms FourierMukai.Perfectness.exists_module_forall_flat_iff
#print axioms FourierMukai.Perfectness.isOpen_setOf_hasFlatRepresentative_localization
#print axioms FourierMukai.Perfectness.exists_away_isPerfect_of_hasFlatRepresentative
#print axioms FourierMukai.Perfectness.hasFlatRepresentative_localization_of_flat
#print axioms FourierMukai.Perfectness.hasFlatRepresentative_of_isScalarTower
#print axioms
  FourierMukai.Perfectness.hasTorAmplitudeGE_iff_exists_hasFlatRepresentative_sections
#print axioms FourierMukai.Perfectness.hasTorAmplitudeGE_pull_of_flat
#print axioms FourierMukai.Perfectness.exists_basicOpen_isPerfect_of_hasTorAmplitudeGE
#print axioms
  FourierMukai.Perfectness.exists_isQuasiCompactSpace_lift_isPerfect_of_range_subset
#print axioms FourierMukai.Perfectness.isOpen_and_iUnion_torAmplitudeLocus
#print axioms FourierMukai.Perfectness.range_pointsMap_subset_perfectLocus_of_isFlat
#print axioms
  FourierMukai.Perfectness.exists_isQuasiCompactSpace_lift_isPerfect_of_isFlat
#print axioms FourierMukai.AlgebraicSpace.pushMem_of_forall_openPointsSubspace
#print axioms FourierMukai.AlgebraicSpace.pushMem_of_forall_isAffineSpace
#print axioms FourierMukai.AlgebraicSpace.exists_retract_push
#print axioms FourierMukai.AlgebraicSpace.PushMem.of_isEtale_of_isAffine
#print axioms FourierMukai.AlgebraicSpace.prop_of_pushMem_of_isEtale
#print axioms FourierMukai.AlgebraicSpace.isZero_pullQc_qcHom_of_isZero_pullQc
#print axioms FourierMukai.Duality.isZero_iff_isZero_push_sheafHomObj_pull
#print axioms FourierMukai.Duality.isIso_iff_isIso_push_sheafHom_pull_map
#print axioms FourierMukai.AlgebraicSpace.qcHomPullbackMap_naturality_left
#print axioms FourierMukai.AlgebraicSpace.qcHomPullbackMap_comp
#print axioms FourierMukai.Duality.isIso_qcHomPullbackMap_of_isOpenImmersion
#print axioms FourierMukai.Duality.isIso_qcHomPullbackMap_of_range_subset_perfectLocus
#print axioms FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_perf_pull_push
#print axioms FourierMukai.Duality.isPerfect_push_of_isPseudoCoherent
#print axioms FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isPseudoCoherent
-- Proper spaces over a field ([Lan26k, Corollary 6.5, proof])
-- The pointwise supremum of a derived tensor product, and of the transform of a complex supported
-- at a closed point ([Lan26k, Lemmas 3.8 and 5.1])
#print axioms FourierMukai.AlgebraicSpace.supp_tensorObj_and_supAt_tensorObj
#print axioms FourierMukai.AlgebraicSpace.dbCoh_pull
#print axioms FourierMukai.AlgebraicSpace.dbCoh_tensorObj_of_perf
#print axioms FourierMukai.AlgebraicSpace.mem_supp_iff_and_supAt_eq_sup_pull_fromSpecStalkHom
#print axioms FourierMukai.AlgebraicSpace.exists_isClosedImmersion_isFinite_comp
#print axioms FourierMukai.Invariance.supAt_transformOver_tensorObj
-- Serre duality over a field, and the cohomology at a point of a complex on a scheme
-- ([Lan26k, Lemmas 2.5, 2.7, 2.8 and 5.1])
#print axioms CategoryTheory.isHomDualizing_singleFunctor
#print axioms AlgebraicGeometry.Space.bijective_toSpanSingleton_id_structureObj
#print axioms FourierMukai.Duality.exists_dual_bijective_upperShriek_fieldSpace
#print axioms AlgebraicGeometry.Space.cohomologyZeroEquiv
#print axioms AlgebraicGeometry.Space.cohomologyZeroEquiv_map
#print axioms FourierMukai.Duality.exists_linearEquiv_dual_cohomologyZero
#print axioms FourierMukai.AlgebraicSpace.isZero_cohomologyStalk_iff_derivedStalk
#print axioms FourierMukai.AlgebraicSpace.supp_eq_univ_of_isDualizingOnRepresented
#print axioms FourierMukai.Duality.supp_upperShriek_fieldSpace
#print axioms FourierMukai.Duality.exists_isSerreTrace_upperShriek
#print axioms FourierMukai.Duality.nonempty_perfTensor_comp_iso
#print axioms FourierMukai.Duality.nonempty_obj_tensorObj_upperShriek_iso
#print axioms FourierMukai.Invariance.supAt_transformOver_tensor_upperShriek
#print axioms FourierMukai.Duality.exists_linearEquiv_dual_cohomologyZero_of_adjunction
#print axioms FourierMukai.Duality.supp_eq_univ_of_adjunction
#print axioms FourierMukai.Duality.exists_nonempty_lift_tensor_comp_iso_of_adjunction
#print axioms FourierMukai.Invariance.supAt_transformOver_tensor_of_adjunction
-- Depth at closed points of Fourier–Mukai partners ([Lan26k, Theorem 5.2])
#print axioms Dualizing.IsNormalizedDualizingComplex.exists_depth_eq_and_isGreatest
#print axioms Stacks.Duality.isNormalizedDualizingComplex_derivedStalk_upperShriek_of_field
#print axioms FourierMukai.Duality.exists_localRingDepth_eq_and_supAt_upperShriek_eq
#print axioms FourierMukai.Invariance.localRingDepth_eq_of_isEquivalenceOn
#print axioms FourierMukai.Invariance.exists_isClosedPt_mem_supp_transformOver
#print axioms FourierMukai.Invariance.exists_isClosedPt_forall_mem_supp_transformOver
#print axioms FourierMukai.Invariance.setOf_localRingDepth_eq_of_isEquivalenceOn
-- The support of a derived tensor product ([Lan26k, Lemma 3.8])
#print axioms FourierMukai.AlgebraicSpace.dminusCoh_tensorObj
-- Complexes supported at a closed point or on a closed subspace ([Lan26k, 4.1 to 4.3])
#print axioms FourierMukai.AlgebraicSpace.exists_perf_supp_eq_singleton
#print axioms FourierMukai.AlgebraicSpace.isZero_rightDerived_and_not_isZero_of_isPowAnnihilated
#print axioms FourierMukai.AlgebraicSpace.isZero_rightDerived_and_not_isZero_globalSections
#print axioms FourierMukai.AlgebraicSpace.nonempty_hom_structureObj_shift_equiv
#print axioms FourierMukai.AlgebraicSpace.supp_dual
#print axioms FourierMukai.AlgebraicSpace.dbCoh_tensorObj_dual
#print axioms FourierMukai.AlgebraicSpace.mem_supp_iff_exists_hom_shift_ne_zero
#print axioms FourierMukai.AlgebraicSpace.exists_isClosedPt_and_hom_shift_ne_zero
#print axioms FourierMukai.AlgebraicSpace.exists_iso_push_nthOrderNeighbourhood
#print axioms FourierMukai.AlgebraicSpace.nonempty_homology_push_iso_of_isFinite
#print axioms FourierMukai.AlgebraicSpace.isZero_modulePushforward_obj_iff_of_isFinite
#print axioms FourierMukai.AlgebraicSpace.sup_push_of_isFinite
-- One-dimensional abelian varieties and their Poincaré sheaf, twisted kernels and the transform of
-- the structure sheaf of a section ([Lan26k, Example 5.3])
#print axioms AlgebraicGeometry.nonempty_relativeDifferentials_iso_unit_of_isAbelianVariety
#print axioms AlgebraicGeometry.genus_eq_one_of_isAbelianVariety
#print axioms Stacks.Groupoids.isInvertible_poincareSheaf
#print axioms Stacks.Groupoids.isTrivial_pullbackOver_one_id_mumfordSheaf
#print axioms Stacks.Groupoids.isTrivial_pullbackOver_id_one_mumfordSheaf
#print axioms Stacks.Groupoids.nonempty_pullbackOver_point_mumfordSheaf_iso
#print axioms Stacks.Groupoids.nonempty_poincareSheaf_iso
#print axioms FourierMukai.IntegralTransform.nonempty_transformOver_twistedKernel_iso
#print axioms FourierMukai.IntegralTransform.isEquivalenceOn_transformOver_twistedKernel
#print axioms FourierMukai.IntegralTransform.nonempty_transformOver_push_section_iso
#print axioms AlgebraicGeometry.Space.smallEtaleDerivedTensorSingleIso
#print axioms AlgebraicGeometry.Space.representedModuleSingleUnitIso
#print axioms AlgebraicGeometry.Space.representedModuleSingleTensorIso
#print axioms AlgebraicGeometry.Space.representedModuleSinglePullbackIso
#print axioms AlgebraicGeometry.Space.ker_unitStructureMap
#print axioms AlgebraicGeometry.Space.representedAssociatedModuleIdealSheafIsoKernel
#print axioms FourierMukai.AlgebraicSpace.nonempty_schemeModule_tensor_iso
#print axioms FourierMukai.AlgebraicSpace.nonempty_schemeModule_pullback_iso
#print axioms FourierMukai.AlgebraicSpace.nonempty_pull_schemeModule_iso
#print axioms FourierMukai.Examples.Elliptic.nonempty_pull_kernel_structureMap_iso
#print axioms FourierMukai.Examples.Elliptic.nonempty_schemeModule_diagonal_iso
#print axioms FourierMukai.Examples.nonempty_pull_squareModule_iso
#print axioms FourierMukai.Examples.isEllipticFibration_of_isAbelianVariety
#print axioms FourierMukai.Examples.nonempty_poincareKernel_iso
#print axioms FourierMukai.Examples.isEquivalenceOn_transformOver_poincareKernel
#print axioms FourierMukai.IntegralTransform.perf_of_tensorObj_iso
#print axioms FourierMukai.Examples.exists_spacePoint_eq
#print axioms FourierMukai.Examples.isClosedPt_spacePoint
#print axioms FourierMukai.Examples.isInvertible_and_isTrivial_poincareSheaf
#print axioms FourierMukai.Examples.isRegularSpace_of_isAbelianVariety
#print axioms FourierMukai.Examples.perf_pointSheaf_and_supp_eq
#print axioms FourierMukai.Examples.nonempty_transformOver_pointSheaf_iso
#print axioms FourierMukai.Examples.supp_transformOver_pointSheaf
#print axioms FourierMukai.Examples.localRingDepth_eq_one
#print axioms FourierMukai.Examples.infinite_supp_transformOver_pointSheaf
#print axioms FourierMukai.AlgebraicSpace.supp_eq_univ_of_tensorObj_iso
#print axioms FourierMukai.AlgebraicSpace.supp_push_structureObj_eq_singleton
-- Zero kernels and regular fibre products (`FourierMukai/Examples/`)
#print axioms AlgebraicGeometry.IsRegular.isRegularRing_tensorProduct
#print axioms Stacks.Curves.InseparableGenus.not_isRegular_of_isPullback_negPlaneCubicCurve
#print axioms FourierMukai.AlgebraicSpace.isRegularSpace_pullback_iff
#print axioms FourierMukai.SingularityCategory.isEquivalence_fibreTransformSg_iff_of_isZero
#print axioms Stacks.RelativeProj.exists_isPullback_projectiveBundleToBase_ι
#print axioms Stacks.RelativeProj.smooth_projectiveBundleToBase
#print axioms Stacks.RelativeProj.surjective_projectiveBundleToBase
#print axioms FourierMukai.Examples.not_isEquivalence_and_isEquivalence_fibreTransformSg
#print axioms FourierMukai.Examples.exists_not_isRegularSpace_pullback_negPlaneCubic
#print axioms FourierMukai.Examples.exists_isEquivalence_and_not_isEquivalence_fibreTransformSg
-- (`FourierMukai/ForStacks/RingTheory/AffineBlowup/RegularLocalRing.lean`):
#print axioms exists_algebraMap_mul_eq_affineBlowup
#print axioms exists_affineBlowup_surjective_mvPolynomial
#print axioms isRegularLocalRing_and_isPartOfRegularSystemOfParameters_affineBlowup
#print axioms isRegularRing_affineBlowup
#print axioms isH1Regular_of_span_range_eq_maximalIdeal
#print axioms IsRegularSystemOfParameters.isH1Regular
-- (`FourierMukai/ForStacks/RingTheory/RegularLocalRing/PartOfSystemOfParameters.lean`):
#print axioms isPartOfRegularSystemOfParameters_iff
#print axioms IsRegularSystemOfParameters.comp_equiv
#print axioms IsRegularSystemOfParameters.span_range_eq_maximalIdeal
#print axioms IsPartOfRegularSystemOfParameters.exists_isRegularSystemOfParameters
#print axioms isRegularLocalRing_and_notMem_maximalIdeal_sq_of_surjective
#print axioms isRegularLocalRing_and_isPartOfRegularSystemOfParameters_cons
-- (`FourierMukai/ForStacks/RingTheory/RegularLocalRing/Valuation.lean`):
#print axioms IsLocalRing.exists_addVal_add_sum_le_sum
