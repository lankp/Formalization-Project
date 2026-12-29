/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/TopLocalCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.IndecomposableInjective
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.DirectSumDecomposition
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.HomologyExt
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MinimalPrimeNonvanishing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityCompleteLocal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.LocalCohomology.LocalizationTriangle.CechExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.DirectSum.Module
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Top local cohomology of a Noetherian local ring

Let `(A, 𝔪)` be a Noetherian local ring of dimension `d`. Then `H^d_𝔪(A)` is nonzero and the
cohomological dimension `cd(A, 𝔪)` of Stacks 0DX8 equals `d`.

## Main results

* `DCAG.LocalCohomology.extSingleRegularLinearEquivHomology` — `Ext^i_A(A, K) = H^i(K)`.
* `DCAG.LocalCohomology.not_isZero_topLocalCohomologyModule_maximalIdeal` and
  `DCAG.LocalCohomology.cohomologicalDimension_maximalIdeal_eq` — both assertions of
  Stacks 0DXE, for a Noetherian local ring whose completion carries a normalized dualizing
  complex.
* `DCAG.LocalCohomology.not_isZero_topLocalCohomologyModule_maximalIdeal'` and
  `DCAG.LocalCohomology.cohomologicalDimension_maximalIdeal_eq'` — both assertions of
  Stacks 0DXE as the source states them, for an arbitrary Noetherian local ring.
* `DCAG.LocalCohomology.exists_isNormalizedDualizingComplex_adicCompletion` — the completion
  of a Noetherian local ring carries a normalized dualizing complex.

## References

* [Stacks Project, Tag 0DXE](https://stacks.math.columbia.edu/tag/0DXE)
* [Stacks Project, Tag 0DXC](https://stacks.math.columbia.edu/tag/0DXC)
* [Stacks Project, Tag 0DXA](https://stacks.math.columbia.edu/tag/0DXA)
* [Stacks Project, Tag 0AAK](https://stacks.math.columbia.edu/tag/0AAK)
* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
* [Stacks Project, Tag 0BFR](https://stacks.math.columbia.edu/tag/0BFR)
* [Stacks Project, Tag 07NV](https://stacks.math.columbia.edu/tag/07NV)
* [Stacks Project, Tag 00MC](https://stacks.math.columbia.edu/tag/00MC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.LocalCohomology

/-- **Extensions of the regular module compute cohomology.** For an object `K` of the unbounded
derived category of `A`-modules, `Ext^i_A(A, K)` is the degree-`i` cohomology module of `K`. -/
def extSingleRegularLinearEquivHomology (A : Type u) [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K i ≃ₗ[A]
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K :=
  letI : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis A A)
  (Dualizing.extFromSingleEquiv A i (ModuleCat.of A A) K).symm.trans
    (((DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A A) K i A).trans
      ModuleCat.homLinearEquiv).trans (LinearMap.ringLmapEquivSelf A A _))

/-! ### Normalized dualizing complexes on completions -/

/-- A normalized dualizing complex at residue-lift index `0` is one at index `u`. -/
theorem isNormalizedDualizingComplex_of_ulift_zero {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] {ω : DerivedCategory (ModuleCat.{u} A)}
    (h : Dualizing.IsNormalizedDualizingComplex.{u, 0} ω) :
    Dualizing.IsNormalizedDualizingComplex.{u, u} ω :=
  ⟨h.1, h.2.map fun e => e.trans
    ((DerivedCategory.singleFunctor (ModuleCat.{u} (IsLocalRing.ResidueField A)) 0).mapIso
      (LinearEquiv.toModuleIso
        (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)))⟩

end DCAG.LocalCohomology

end
