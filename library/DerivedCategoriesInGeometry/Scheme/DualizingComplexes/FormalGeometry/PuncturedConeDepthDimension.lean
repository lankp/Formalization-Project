/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/PuncturedConeDepthDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.EssentiallyFiniteType
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ubiquity
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Preliminaries.DerivedCategories.DerivedCategory.CanonicalDeltaFunctor
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.IndecomposableInjective
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.DirectSumDecomposition
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Preliminaries.MoreOnAlgebra.LocalCohomology.SectionsWithSupport
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionSpecialization
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Criteria
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedZeroDimensional
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Height
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import Preliminaries.CommutativeAlgebra.Ext.BaseChange
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.DerivedCategories.HomologyFunctorLinear
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.Injectives.KInjective.FunctorialResolution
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
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.LocalCohomology.ModulesSupportedIn
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.Categories.Subobject.Butterfly
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.LinearAlgebra.Basis.Prod
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Support
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.RingTheory.Depth.Rees
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.QuotSMulTop
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.GlobalFromLocal
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Mathlib.Topology.Inseparable
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UniversallyCatenary

/-!
# The depth–dimension inequality on a punctured cone

Let `π : L → P` be the cone of an invertible sheaf on a scheme `P`, let `U ⊆ L` be the
punctured cone and let `A` be the section ring, so that `U` is an open subscheme of `Spec A`.
A coherent sheaf `𝓕` on `P` pulls back to `𝓕_U = (π|_U)^*𝓕` on `U`, which is `M̃|_U` for a
finite `A`-module `M`.

A bound `depth(𝓕_p) + dim({p}‾) > σ` at the points `p ∈ P` outside the zero scheme of a section
gives the bound `depth(M_𝔭) + dim((A/𝔭)_𝔮) > σ + 1` at the relevant pairs of primes of `A` that
appears in Faltings' annihilator theorem
(`DCAG.LocalCohomology.exists_ideal_le_annihilator_localCohomology_iff`, Stacks 0EFC). Since
`π|_U` is smooth of relative dimension `1`, a point `u` of `U` over `p` is either the generic
point of the fibre, where `depth(𝓕_{U,u}) = depth(𝓕_p)` and `dim({u}‾) = dim({p}‾) + 1`, or a
closed point of the fibre, where `depth(𝓕_{U,u}) = depth(𝓕_p) + 1` and `dim({u}‾) = dim({p}‾)`.
Either way the sum rises by exactly one.

## Main results

* `DCAG.Algebraization.exists_isDualizingComplex_of_finiteType_field` — a finite type algebra
  over a field has a dualizing complex.

## Implementation notes

The base is abstract: a map `proj` from the primes of `A` to an index type `P`, together with
the two functions `baseDepth` and `baseDim` recording `depth(𝓕_p)` and `dim({p}‾)` at a point
of the base. Nothing about `P` is used beyond those three, so the translation applies to any
situation producing the fibre dichotomy, and the geometry of the cone enters only through the
hypothesis `hsplit`. That hypothesis is the source's dichotomy verbatim: smoothness of `π|_U`,
its relative dimension and the splitting of a fibre into its generic point and its closed
points are what produce it, and it is not discharged here.

The source's `dim({u}‾)` is already written as `dim((A/𝔭)_𝔮)`, the dimension of the local ring
of `V(𝔭)` at `𝔮`; the two agree in the situation of 0EL1 because every point of `Z = Spec A₀`
is closed, and that identification is part of `hsplit` rather than a separate step.

Depth takes values in `ℕ∞` and Krull dimension in `WithBot ℕ∞`; both are placed in `EInt` by
`DCAG.Algebraization.enatToEInt` and `DCAG.Algebraization.krullDimToEInt`, as in the
statement of Faltings' theorem.

## References

* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 0EFC](https://stacks.math.columbia.edu/tag/0EFC), Faltings' annihilator
  theorem.
* [Stacks Project, Tag 0EKG](https://stacks.math.columbia.edu/tag/0EKG), the cone.
* [Stacks Project, Tag 0A7K](https://stacks.math.columbia.edu/tag/0A7K), dualizing complexes
  over an algebra essentially of finite type.
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.Algebraization

/-! ### Discharging the dualizing-complex hypothesis -/

/-- A finite type algebra over a field has a dualizing complex. -/
public theorem exists_isDualizingComplex_of_finiteType_field (k : Type u) [Field k]
    (A : Type u) [CommRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ K : DerivedCategory (ModuleCat.{u} A), Dualizing.IsDualizingComplex K := by
  obtain ⟨K, hK⟩ := Dualizing.exists_isDualizingComplex k
  obtain ⟨_hA, L, hL⟩ := Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType
    (Dualizing.isEssentiallyOfFiniteType_of_finiteType (A := k) (C := A) inferInstance) K hK
  exact ⟨L, hL⟩

end DCAG.Algebraization

end
