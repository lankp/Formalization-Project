/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExtensionZeroCoherent/DeligneSystemHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FunctorToTypes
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
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule

/-!
# Bounded complexes with coherent cohomology

The full subcategory `D^b_Coh(𝒪_X)` of the derived category of a scheme, and the connectedness of
the category that indexes inverse sequences.

## Main definitions

* `boundedCoherentDerived`, `BoundedCoherentDerived`: the property and the subcategory.

## Main results

* `isConnected_liftedSequenceIndex`: the index category is connected.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] HasDerivedCategory.standard

universe v u

namespace CategoryTheory.Pro

/-- The index category of inverse sequences, in a given universe, is connected. -/
instance isConnected_liftedSequenceIndex :
    IsConnected (ULiftHom.{v} (ULift.{v} ℕᵒᵖ)) :=
  have : IsConnected ℕ := IsFiltered.isConnected ℕ
  have : IsConnected (ℕᵒᵖ) := isConnected_op
  isConnected_of_equivalent (ULiftHomULiftCategory.equiv ℕᵒᵖ)

end CategoryTheory.Pro

namespace AlgebraicGeometry

/-- The property of complexes on `X` to have bounded coherent cohomology. -/
abbrev boundedCoherentDerived (X : Scheme.{u}) :=
  DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent)

/-- The category `D^b_Coh(𝒪_X)`. -/
abbrev BoundedCoherentDerived (X : Scheme.{u}) :=
  (boundedCoherentDerived X).FullSubcategory

end AlgebraicGeometry
