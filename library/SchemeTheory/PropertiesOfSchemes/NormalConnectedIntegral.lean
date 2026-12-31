/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/NormalConnectedIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.DenominatorSupport
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Divisors.TensorComparison
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.GroupoidSchemes.OverField.QuasiCompact
public import SchemeTheory.GroupoidSchemes.OverField.Separated
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.NormalCoproduct
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.LiftInvertible.Surjective
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# Connected normal schemes are integral

## Main results

* `AlgebraicGeometry.isIntegral_of_isNormal_of_connectedSpace`: a connected locally Noetherian
  normal scheme is integral.

## References

* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
* [Stacks Project, Tag 033I](https://stacks.math.columbia.edu/tag/033I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A connected locally Noetherian normal scheme is integral. -/
theorem isIntegral_of_isNormal_of_connectedSpace (X : Scheme.{u}) [IsLocallyNoetherian X]
    [IsNormal X] [ConnectedSpace X] : IsIntegral X := by
  obtain ⟨ι, Y, -, hI, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).1 inferInstance
  have : ConnectedSpace (∐ Y : Scheme.{u}) :=
    e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous
  have : ConnectedSpace (Σ i, Y i) :=
    (sigmaMk Y).symm.surjective.connectedSpace (sigmaMk Y).symm.continuous
  obtain ⟨i, t, -, ht⟩ := Sigma.isConnected_iff.1 (isConnected_univ (α := Σ i, Y i))
  have hsurj : Function.Surjective (Sigma.ι Y i) := by
    intro z
    obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk Y).surjective z
    have hmem : (⟨j, y⟩ : Σ i, Y i) ∈ Sigma.mk i '' t := ht ▸ Set.mem_univ _
    obtain ⟨y', -, hy'⟩ := hmem
    cases hy'
    exact ⟨y', (sigmaMk_mk Y i y').symm⟩
  have : Surjective (Sigma.ι Y i) := ⟨hsurj⟩
  have : IsIso (Sigma.ι Y i) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  have := hI i
  have : IsIntegral (∐ Y : Scheme.{u}) := IsIntegral.of_isIso (Sigma.ι Y i)
  exact IsIntegral.of_isIso e.inv

end AlgebraicGeometry
