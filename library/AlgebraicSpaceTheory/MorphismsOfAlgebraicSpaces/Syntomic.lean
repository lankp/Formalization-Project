/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.SmoothAlgebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import SchemeTheory.MorphismsOfSchemes.Syntomic.RingHomProperty
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Mathlib.RingTheory.Smooth.Quotient
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.Module
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SquareZeroLiftStage
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MappingProperty
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MixedStage
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Mathlib.Algebra.Module.SpanRankOperations
public import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
public import Preliminaries.MoreOnAlgebra.Descent
public import Preliminaries.MoreOnAlgebra.Ideal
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
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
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
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Etale.Descent
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Syntomic

/-!
# Permanence properties of syntomic morphisms of algebraic spaces

Syntomicity of a morphism of algebraic spaces over a scheme `S`, in the sense of Tag 03Z7, is
the condition of Tag 03MJ that the underlying scheme morphism of every commuting square of
étale scheme charts be syntomic. This file proves that a syntomic morphism of algebraic spaces
is flat and locally of finite presentation, and that the class of syntomic morphisms is stable
under composition and under base change.

The first two statements are implications between chart conditions and are proved chart by
chart from the corresponding statements about morphisms of schemes, Tags 01UK and 01UL.

Composition and base change go instead through the comparison of the every-chart condition of
Tag 03MJ with its one-surjective-chart form, which needs syntomicity of morphisms of *schemes*
to be étale local on the source and target in the sense of Tag 04QZ. That is Tag 04R3 for
syntomicity, proved here from the étale source-locality of syntomic morphisms of schemes,
`AlgebraicGeometry.Syntomic.isLocalAtSource_etalePrecoverage`.

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_isSyntomic`: **Stacks 0DEY**.
* `AlgebraicGeometry.Space.isFlat_of_isSyntomic`: **Stacks 0DEZ**.

## Implementation notes

Tags 0DEY, 0DEZ and 06C9 need no algebraic-space hypothesis: all three are implications between
chart conditions, proved chart by chart, so they hold for arbitrary morphisms of presheaves on
the big fppf site. Tags 03Z8 and 03Z9 do need them, because they pass through the comparison of
the every-chart condition with the one-surjective-chart condition of Tag 03MJ, which takes
atlases of the spaces involved.

Of the three conditions of Tag 04QZ for syntomicity, two are immediate. Étale base change is
the special case of arbitrary base change, which is Tag 01UI. Composition with an étale
morphism on either side preserves syntomicity, because an étale morphism of schemes is smooth
and hence syntomic (Tag 01VD) and syntomic morphisms compose (Tag 01UH); these two are
`AlgebraicGeometry.Syntomic.respectsLeft_etale` and
`AlgebraicGeometry.Syntomic.respectsRight_etale`. The third condition, the local criterion, is
supplied by `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource` from étale
source-locality, which is the syntomic case of Tag 02KM and is proved in
`StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SyntomicLocalAtSource`.

Inside the namespace `AlgebraicGeometry.Space` the scheme-morphism class `Syntomic` and the two
scheme-level lemmas of Tags 01UK and 01UL are written with an explicit `_root_.`, as in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/Syntomic.lean`, because the
unqualified names would be
read in the `Space` namespace.

## References

* [Stacks Project, Tag 01UH](https://stacks.math.columbia.edu/tag/01UH)
* [Stacks Project, Tag 01UI](https://stacks.math.columbia.edu/tag/01UI)
* [Stacks Project, Tag 01UK](https://stacks.math.columbia.edu/tag/01UK)
* [Stacks Project, Tag 01UL](https://stacks.math.columbia.edu/tag/01UL)
* [Stacks Project, Tag 01VD](https://stacks.math.columbia.edu/tag/01VD)
* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03Z7](https://stacks.math.columbia.edu/tag/03Z7)
* [Stacks Project, Tag 03Z8](https://stacks.math.columbia.edu/tag/03Z8)
* [Stacks Project, Tag 03Z9](https://stacks.math.columbia.edu/tag/03Z9)
* [Stacks Project, Tag 04QZ](https://stacks.math.columbia.edu/tag/04QZ)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
* [Stacks Project, Tag 069K](https://stacks.math.columbia.edu/tag/069K)
* [Stacks Project, Tag 06C9](https://stacks.math.columbia.edu/tag/06C9)
* [Stacks Project, Tag 0AML](https://stacks.math.columbia.edu/tag/0AML)
* [Stacks Project, Tag 0AMM](https://stacks.math.columbia.edu/tag/0AMM)
* [Stacks Project, Tag 0DEY](https://stacks.math.columbia.edu/tag/0DEY)
* [Stacks Project, Tag 0DEZ](https://stacks.math.columbia.edu/tag/0DEZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Flatness and local finite presentation -/

/-- **Stacks 0DEY.** A syntomic morphism of algebraic spaces over `S` is locally of finite
presentation.

Both properties are the condition of Tag 03MJ on every commuting square of étale charts, so the
statement is the scheme-level implication of [Stacks Project, Tag 01UK] quantified over the
charts. -/
@[stacks 0DEY]
theorem isLocallyOfFinitePresentation_of_isSyntomic {f : X ⟶ Y}
    (hf : IsSyntomic B S hS f) : IsLocallyOfFinitePresentation B S hS f :=
  fun U V a b h ha hb hsq =>
    _root_.AlgebraicGeometry.locallyOfFinitePresentation (hf U V a b h ha hb hsq)

/-- **Stacks 0DEZ.** A syntomic morphism of algebraic spaces over `S` is flat.

Both properties are the condition of Tag 03MJ on every commuting square of étale charts, so the
statement is the scheme-level implication of [Stacks Project, Tag 01UL] quantified over the
charts. -/
@[stacks 0DEZ]
theorem isFlat_of_isSyntomic {f : X ⟶ Y} (hf : IsSyntomic B S hS f) : IsFlat B S hS f :=
  fun U V a b h ha hb hsq => _root_.AlgebraicGeometry.flat (hf U V a b h ha hb hsq)

/-! ### Composition and base change -/

/-- **Stacks 06CP.** A smooth morphism of algebraic spaces over `S` is syntomic.

On each commuting square of étale charts the underlying morphism of schemes is smooth, hence
syntomic by `AlgebraicGeometry.syntomic_of_smooth`, which is Stacks 01VD. -/
@[stacks 06CP]
theorem isSyntomic_of_isSmooth (f : X ⟶ Y) (hf : IsSmooth B S hS f) :
    IsSyntomic B S hS f := fun U V a b h ha hb hcomm ↦
  @syntomic_of_smooth _ _ _ (hf U V a b h ha hb hcomm)

end Space

end AlgebraicGeometry

end
