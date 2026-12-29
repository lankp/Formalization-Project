/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/MinimalComplexFreeCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Filtration
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.HomologicalAlgebra.LengthDegeneration
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.TrivialSummands
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.HomEquations
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import Preliminaries.MoreOnAlgebra.Perfect.Saturation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.KProjectiveHomotopyEquiv
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.ProjectiveComparison
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.RepresentativeDiagonal
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedTheta
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedBelowCase
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.PerfectAndCurrying
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFlatBaseChange
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.MoreOnAlgebra.KFlat.Closure
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.MoreOnAlgebra.Tor.KFlatResolutionSingleTensor
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.HomComplex.RingEquivTransport
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.BLinear
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.Equivariance
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RelativeComposition
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjectiveLocalize
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.EpiResData
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Minimal complexes with projective cohomology have zero differentials

Let `A` be a local ring with maximal ideal `𝔪` and let `F` be a bounded above complex of finite
`A`-modules which is *minimal*: every differential has image in `𝔪 F`. If every cohomology module
of `F` is projective then every differential of `F` vanishes.

The argument is a descending induction on the degree. Once the differential out of degree `i`
vanishes, `H^i(F)` is the cokernel of the differential into degree `i`; if it is projective, the
image of that differential is a direct summand of `F^i`, contained in `𝔪 F^i` by minimality,
hence zero by Nakayama's lemma.

This is the algebra behind the reduction of the finite local freeness of the de Rham cohomology
sheaves of a proper smooth morphism over `ℚ` ([Stacks, Tag 0FMN], which defers the proof) to the
Artinian local case: a minimal complex over a Noetherian local ring whose reductions modulo every
power of the maximal ideal have free cohomology has zero differentials, by this file and Krull's
intersection theorem.

## Main results

No `@[stacks]` attribute is carried: these are tools.

## References

* [Stacks Project, Tag 0FMN](https://stacks.math.columbia.edu/tag/0FMN)
* [Stacks Project, Tag 00DV](https://stacks.math.columbia.edu/tag/00DV)
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Perfect

open CochainComplex.DerivedExtensionScalars

universe w w'

variable {A : Type u} [CommRing A]

/-- **The cohomology of a perfect object over a Noetherian ring is finite**: it is a subquotient
of a term of a bounded complex of finite modules. -/
theorem module_finite_homology_of_isPerfect {R : Type u} [CommRing R] [IsNoetherianRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsPerfect M) (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) := by
  obtain ⟨P, a, b, -, -, hfin, -, ⟨eM⟩⟩ := hM
  have := hfin i
  have : IsNoetherian R (P.cycles i) :=
    isNoetherian_of_injective (P.iCycles i).hom
      ((ModuleCat.mono_iff_injective (P.iCycles i)).1 inferInstance)
  have : Module.Finite R (P.homology i) :=
    Module.Finite.of_surjective (P.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective (P.homologyπ i)).1 inferInstance)
  have : Module.Finite R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj P) :=
    inferInstanceAs (Module.Finite R (P.homology i))
  exact Module.Finite.equiv
    (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app P).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso eM.symm).toLinearEquiv

end DCAG.Perfect

end
