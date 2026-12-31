/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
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
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.DividedPowerTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.StageUnion
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation

/-!
# The variables of the presentation given by a mapping property

AxiomMath's `gradedDividedPowerPolynomialOfMappingProperty` presents an algebra with a family of
homogeneous variables and the mapping property of a free divided power algebra as a graded
divided power polynomial algebra.  This file records that the variables of the presentation are
the given family.

## Main results

* `DividedPowers.TateResolution.gradedDividedPowerPolynomialOfMappingProperty_indices`,
  `DividedPowers.TateResolution.gradedDividedPowerPolynomialOfMappingProperty_generator`: the
  index sets and the variables of the presentation.

## Tags

divided power polynomial algebra, mapping property
-/

public section

namespace DividedPowers.TateResolution

universe u v z

variable {R : Type u} {P : Type v} {C : Type z} [CommRing R] [Ring P] [Algebra R P] [Ring C]
  [Algebra R C] {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ) (ι : P →ₐ[R] C) {Jdx : ℕ → Type z} (T : (Σ n : ℕ, Jdx n) → C)
  [IsHomogeneousVariableFamily Cᵢ ι T] (hdeg : ∀ j : (Σ n : ℕ, Jdx n), T j ∈ Cᵢ (j.1 + 1))
  (hιinj : Function.Injective ι)
  (hfin : ∀ x : C, ∃ S : Finset (Σ n : ℕ, Jdx n), x ∈ finiteVariableStage δ ι T S)
  (hmap : HasVariableMappingProperty δ ι T)

/-- The index sets of the variables of the presentation given by a mapping property are those
of the given family. -/
@[simp]
theorem gradedDividedPowerPolynomialOfMappingProperty_indices :
    (gradedDividedPowerPolynomialOfMappingProperty δ ι T hdeg hιinj hfin hmap).indices = Jdx :=
  rfl

/-- The variables of the presentation given by a mapping property are the given family. -/
@[simp]
theorem gradedDividedPowerPolynomialOfMappingProperty_generator :
    (gradedDividedPowerPolynomialOfMappingProperty δ ι T hdeg hιinj hfin hmap).generator = T :=
  rfl

end DividedPowers.TateResolution
