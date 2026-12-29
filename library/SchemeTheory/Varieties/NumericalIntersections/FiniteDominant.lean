/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/FiniteDominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.CohomologyOfSchemes.ClauseThree.Basic
public import SchemeTheory.CohomologyOfSchemes.NoetherianDevissage
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import SchemeTheory.PropertiesOfSchemes.AmpleCohomologicalCriterion.Twist
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.AffineFromNegativeTwists
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.LongExactSequence
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import Preliminaries.SheavesOfModules.ProjectionFormula.HigherDirectImage
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.FlatPullbackCycles.SchemeTheoreticImage
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import Preliminaries.CohomologyOfSheaves.ProjectiveCoherentImage.Basic
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionDominant
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FunctionFieldDegree
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Varieties.EulerChar.AdditivityUnconditional
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.UniformVanishing
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Basic
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.EulerChar.EulerCharacteristic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.RightDerivedInjectiveModel
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Exact.Basic
public import Preliminaries.Categories.Subobject.CokernelOfLE
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.InducedFiltration
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Mathlib.Algebra.BigOperators.Finprod
public import Preliminaries.CohomologyOfSheaves.Leray.Assembled
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.AlgebraicCurves.UniformizerDifferential
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.MoreOnAlgebra.KaehlerDifferential.CartierEquality
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Preliminaries.MoreOnAlgebra.PBasis
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import SchemeTheory.Varieties.NumericalIntersections.Components

/-!
# Degrees multiply along a finite dominant morphism of proper varieties

Let `k` be a field and let `f : Y ⟶ X` be a finite dominant morphism of proper varieties over
`k`.  Let `𝓛` be an invertible `𝒪_X`-module.  [Stacks, Tag 0BEX] computes the degree of `Y` with
respect to the pullback as the degree of `f` times the degree of `X`:

`deg_{f^*𝓛}(Y) = deg(f) deg_𝓛(X)`,

the degree of `f` being `AlgebraicGeometry.degreeOver` of [Stacks, Morphisms, Definition 02NY]
and the degree of a variety being the self-intersection number `(𝓛^d · Z)` for `d` its
dimension, which is [Stacks, Tag 0BEW].

## Main results

* `AlgebraicGeometry.surjective_of_isIntegralHom_of_isDominant`: an integral dominant morphism is
  surjective, which is what makes `f(Y) = X` and `dim Y = dim X`.

## Implementation notes

**The route is the source's.**  [Stacks, Tag 0BET], available here as
`AlgebraicGeometry.intersectionNumber_pullback_eq_degreeOver_mul`, is the same formula for an
integral closed subscheme `Z ⊂ Y` and the scheme-theoretic image `f(Z)`; Tag 0BEX is its case
`Z = Y`, where the image is the whole of `X`.  Three things have to be said to read it that way,
and they are the three auxiliary results above: `f` is surjective, so `f(Y)` is `X` as a closed
subscheme and `dim Y = dim X` ([Stacks, Tag 0ECG]); the intersection number against `f(Y)` is
therefore the intersection number against `X`; and `deg(Y/f(Y))` is `deg(Y/X)`.

**Ampleness.**  The source states the formula for an ample `𝓛`, since that is where `deg_𝓛` is
called a degree.  Ampleness is used nowhere in the proof — neither side needs it to be formed,
as `AlgebraicGeometry.degreeWithRespectTo` is `AlgebraicGeometry.selfIntersectionNumber` with an
inert ampleness argument — so the work is done for an arbitrary invertible module and the
source's ample statement is read off from it.  It is read off with no hypothesis added: the
ampleness of `f^*𝓛` that the left-hand side needs is supplied, not assumed, by
`AlgebraicGeometry.isAmple_pullback_of_isFinite`, which is [Stacks, Tag 0892] part (2) for a
finite morphism.

**The dimension.**  The common dimension `d` is passed as a natural number together with
`topologicalKrullDim X = d`, exactly as in `AlgebraicGeometry.degreeWithRespectTo`: that
hypothesis is what makes `d` the source's `dim(X)`, and `d` is determined by `X`.  The dimension
of `Y` is then `d` as well, by surjectivity and integrality of `f`, and is not a second
hypothesis.

**Invariance of the intersection number.**  `AlgebraicGeometry.intersectionNumber` computes the
Euler characteristics on the subscheme, so moving from `f(Y)` to `X` is a comparison across an
isomorphism of schemes.  It is made on `X`, not upstairs: the projection formula
`AlgebraicGeometry.eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion` turns each
Euler characteristic on the subscheme into one on `X` of a twist of the direct image of the
structure sheaf, and there the only comparison left is
`AlgebraicGeometry.pushforwardUnitIso`, that the direct image of the structure sheaf along an
isomorphism is the structure sheaf.

## References

* [Stacks Project, Tag 0BEX](https://stacks.math.columbia.edu/tag/0BEX)
* [Stacks Project, Tag 0BET](https://stacks.math.columbia.edu/tag/0BET)
* [Stacks Project, Tag 0BEW](https://stacks.math.columbia.edu/tag/0BEW)
* [Stacks Project, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP)
* [Stacks Project, Tag 02NY](https://stacks.math.columbia.edu/tag/02NY)
* [Stacks Project, Tag 0ECG](https://stacks.math.columbia.edu/tag/0ECG)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] twistedSheaf_isCoherent isCoherent_pushforward_of_isClosedImmersion
  DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent

/-! ### An integral dominant morphism is surjective -/

/-- **An integral dominant morphism of schemes is surjective.**  An integral morphism is closed,
so its range is a closed set; dominance says that range is dense, hence everything. -/
@[ega "IV 6.15.5" "more general"]
public theorem surjective_of_isIntegralHom_of_isDominant {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsIntegralHom f] [IsDominant f] : Surjective f := by
  refine ⟨fun x => ?_⟩
  have hx := (isDominant_iff f).mp ‹IsDominant f› x
  rwa [f.isClosedMap.isClosed_range.closure_eq] at hx

/-- **A finite dominant morphism of schemes preserves the dimension.**  It is integral and, by
`AlgebraicGeometry.surjective_of_isIntegralHom_of_isDominant`, surjective, so this is
[Stacks, Tag 0ECG]. -/
@[ega "IV 5.4.1" "special case", ega "IV 5.4.2" "more general", ega "IV 5.6.6" "special case"]
public theorem topologicalKrullDim_eq_of_isFinite_of_isDominant {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsFinite f] [IsDominant f] : topologicalKrullDim Y = topologicalKrullDim X :=
  have := surjective_of_isIntegralHom_of_isDominant f
  topologicalKrullDim_eq_of_isIntegralHom_of_surjective f

end AlgebraicGeometry

end
