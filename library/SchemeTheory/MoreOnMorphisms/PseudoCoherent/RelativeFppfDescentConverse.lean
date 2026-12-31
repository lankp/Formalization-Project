/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeFppfDescentConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffinePushforwardExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionComplexLevel
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.BaseLocalization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.Flat
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.ConstructionsOfSchemes.FromSpecImageTop
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Absolute
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.LimitsOfSchemes.OverPullback
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairDerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentThree.TorIndependenceBaseChange
public import SchemeTheory.MoreOnMorphisms.Topologies.Fppf.LocallyQuasiFiniteRefinement
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension

/-!
# Finite projective faithfully flat algebras

## Main results

* `AlgebraicGeometry.exists_linearMap_eq_one_of_faithfullyFlat`: such an `A`-algebra `B` has an
  `A`-linear map `B → A` with `1 ↦ 1`.

## References

* [Stacks Project, Tag 0CSN](https://stacks.math.columbia.edu/tag/0CSN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPullback)
open DCAG.DerivedTensor.RingedSite (canonicalDerivedTensorProduct)

universe v u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `B` be an `A`-algebra that is finite projective and faithfully flat as a module.  Then there
is an `A`-linear map `B → A` with `1 ↦ 1`. -/
public theorem exists_linearMap_eq_one_of_faithfullyFlat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Projective A B] [Module.FaithfullyFlat A B] :
    ∃ r : B →ₗ[A] A, r 1 = 1 := by
  classical
  obtain ⟨n, p, i, -, -, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective A B
  let c : Fin n → A := fun j ↦ i (1 : B) j
  have hc : Ideal.span (Set.range c) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hci : ∀ j, c j ∈ m := fun j ↦ hle (Ideal.subset_span ⟨j, rfl⟩)
    have hdecomp : i (1 : B) = ∑ j, c j • (Pi.single j (1 : A)) := by
      ext j
      simp [c, Finset.sum_apply, Pi.single_apply]
    have hone : (1 : B) ∈ m • (⊤ : Submodule A B) := by
      have hpi1 : p (i (1 : B)) = 1 := by
        simpa using congrArg (fun q : B →ₗ[A] B ↦ q 1) hpi
      rw [← hpi1, hdecomp, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem_smul (hci j) trivial
    apply Module.FaithfullyFlat.submodule_ne_top (M := B) hm
    rw [Ideal.smul_top_eq_map] at hone ⊢
    rw [eq_top_iff]
    intro x _
    simpa using (Ideal.map (algebraMap A B) m).mul_mem_left x hone
  have hmem : (1 : A) ∈ Ideal.span (Set.range c) := by rw [hc]; trivial
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun (v := c)).mp hmem
  refine ⟨∑ j, a j • (LinearMap.proj j).comp i, ?_⟩
  simpa [c, mul_comm] using ha

end AlgebraicGeometry
