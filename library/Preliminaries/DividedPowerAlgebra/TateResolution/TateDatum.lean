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
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradeHomologyMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateTower

/-!
# Cycles and boundaries of a divided power differential graded algebra

For a divided power differential graded algebra $A$ over $R$, in the form of AxiomMath's
`TateDatum`, this file names the submodules of the cycles and of the boundaries of a given degree
and describes them for the zero differential.

## Main definitions

* `DividedPowers.TateResolution.TateDatum.cycles`, `TateDatum.boundaries`: the cycles and the
  boundaries of a given degree.

## Main results

* `DividedPowers.TateResolution.tateDatumOfZeroDifferential_differential`: the differential of
  AxiomMath's `tateDatumOfZeroDifferential` is zero.
* `DividedPowers.TateResolution.TateDatum.boundaries_tateDatumOfZeroDifferential`: an algebra
  with zero differential has no boundaries other than `0`.

## Tags

divided power algebra, differential graded algebra, cycle, boundary
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

variable {R : Type u} [CommRing R]

/-- The cycles of degree `m` of a divided power DG algebra, as a submodule.  It is an
abbreviation so that the statements about `homogeneousCycles` apply to it as they stand. -/
abbrev TateDatum.cycles (C : TateDatum.{u, v} R) (m : ℕ) : Submodule R C.algebra.carrier :=
  homogeneousCycles C.algebra.grade C.differential m

/-- An element is a cycle of degree `m` if and only if it is homogeneous of degree `m` and its
differential vanishes. -/
theorem TateDatum.mem_cycles_iff {C : TateDatum.{u, v} R} {m : ℕ} {x : C.algebra.carrier} :
    x ∈ C.cycles m ↔ x ∈ C.algebra.grade m ∧ C.differential x = 0 :=
  mem_homogeneousCycles_iff

/-- The boundaries of degree `m` of a divided power DG algebra, as a submodule: the differentials
of the elements of degree `m + 1`.  It is an abbreviation so that the statements about
`homogeneousBoundaries` apply to it as they stand. -/
abbrev TateDatum.boundaries (C : TateDatum.{u, v} R) (m : ℕ) : Submodule R C.algebra.carrier :=
  homogeneousBoundaries C.algebra.grade C.differential m

/-- An element is a boundary of degree `m` if and only if it is the differential of an element
of degree `m + 1`. -/
theorem TateDatum.mem_boundaries_iff {C : TateDatum.{u, v} R} {m : ℕ} {x : C.algebra.carrier} :
    x ∈ C.boundaries m ↔ ∃ b ∈ C.algebra.grade (m + 1), C.differential b = x :=
  mem_homogeneousBoundaries_iff

/-- The algebra of AxiomMath's `tateDatumOfZeroDifferential` is the given one. -/
@[simp]
theorem tateDatumOfZeroDifferential_algebra (A : GradedDPAlgebra.{u, max u v} R) :
    (tateDatumOfZeroDifferential.{u, v} A).algebra = A :=
  rfl

/-- The differential of AxiomMath's `tateDatumOfZeroDifferential` is zero. -/
@[simp]
theorem tateDatumOfZeroDifferential_differential (A : GradedDPAlgebra.{u, max u v} R) :
    (tateDatumOfZeroDifferential.{u, v} A).differential = 0 :=
  rfl

/-- A divided power algebra with the zero differential has no boundaries other than `0`. -/
@[simp]
theorem TateDatum.boundaries_tateDatumOfZeroDifferential (A : GradedDPAlgebra.{u, max u v} R)
    (m : ℕ) : (tateDatumOfZeroDifferential.{u, v} A).boundaries m = ⊥ := by
  rw [TateDatum.boundaries, homogeneousBoundaries, tateDatumOfZeroDifferential_differential,
    Submodule.map_zero]

end DividedPowers.TateResolution
