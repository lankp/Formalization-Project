/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RelativeHomothety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedTensorHom
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.ProjectiveComparison
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.RepresentativeDiagonal
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedTheta
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedBelowCase
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.PerfectAndCurrying
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.FlatComplex
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Lifting
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Algebra.Module.StablyFree.Basic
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.Flat
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.FlatBaseChangeHomology
public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.MateReduction
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import Preliminaries.MoreOnAlgebra.PerfectPresentation

/-!
# The derived endomorphisms of a relative dualizing complex

Let `R → A` be a flat ring map of finite presentation and let `K` be a relative dualizing complex
for `R → A` in the sense of [stacks 0E2C].  [stacks 0E2G] asserts that the canonical map
`A ⟶ RHom_A(K, K)` — the derived homothety `Dualizing.derivedHomothety` of [stacks 0A7C], taken
for the derived tensor--Hom adjunction of [stacks 0A63] — is an isomorphism.  This file proves it
in special cases and relative to a reference object.

## Main definitions

* `Dualizing.relativeHomothety`: the derived homothety `A ⟶ RHom_A(K, K)` at the derived
  tensor--Hom adjunction of [stacks 0A63].

## References

* [Stacks Project, Tag 0E2G](https://stacks.math.columbia.edu/tag/0E2G)
* [Stacks Project, Tag 0E2D](https://stacks.math.columbia.edu/tag/0E2D)
* [Stacks Project, Tag 0E2E](https://stacks.math.columbia.edu/tag/0E2E)
* [Stacks Project, Tag 0E2C](https://stacks.math.columbia.edu/tag/0E2C)
* [Stacks Project, Tag 0BZW](https://stacks.math.columbia.edu/tag/0BZW)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace Dualizing

open DCAG.DerivedHom

noncomputable section

/-! ### Stacks 0E2G -/

section Relative

attribute [local instance] HasDerivedCategory.standard

universe u

/-- The derived homothety `A ⟶ RHom_A(K, K)` of [stacks 0A7C] at the derived tensor--Hom
adjunction of [stacks 0A63], with the module universe of that adjunction instantiated at the
ring universe. -/
abbrev relativeHomothety (A : Type u) [CommRing A] (K : DerivedCategory (ModuleCat.{u} A)) :
    derivedTensorUnit.{u, 0} A ⟶
      (derivedHomAdjunctionOverRing.{u, 0} A).hom.obj (Opposite.op K, K) :=
  derivedHomothety (derivedHomAdjunctionOverRing.{u, 0} A) (derivedTensorUnit.{u, 0} A)
    (derivedTensorUnitLeft.{u, 0} A) K

end Relative

end

end Dualizing

end
