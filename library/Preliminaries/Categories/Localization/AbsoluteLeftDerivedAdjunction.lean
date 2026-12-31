/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/AbsoluteLeftDerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# Derived adjunction when the right adjoint is exact

Let `L ⊣ R` be an adjunction of additive functors between abelian categories with derived
categories, with `R` exact. A left derived functor of the degreewise `L` on the unbounded homotopy
category which is absolute, that is, remains a left derived functor after post-composition with
the functor `R.mapDerivedCategory` induced by `R`, is left adjoint to `R.mapDerivedCategory`. A
left derived functor computed by a resolving class of objects is absolute, so the adjunction holds
whenever the left derived functor of `L` is computed by resolutions.

## Main results

* `CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact` and
  `CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategory_comp_of_exact`: the derived
  functor of an exact functor is an absolute right derived functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
  CategoryTheory.LeftDerivedByResolutions

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]

namespace Functor

variable (R : B ⥤ A) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The functor induced by an exact functor on unbounded derived categories is the right derived
functor of its degreewise action on the homotopy category. -/
public lemma isRightDerivedFunctor_mapDerivedCategory_of_exact :
    R.mapDerivedCategory.IsRightDerivedFunctor R.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ R.mapDerivedCategoryFactorsh

/-- The degreewise action of an exact functor on the homotopy category, followed by the
localization, inverts quasi-isomorphisms. -/
public lemma isInvertedBy_mapHomotopyCategory_comp_Qh_of_exact :
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)).IsInvertedBy
      (R.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) := by
  rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ R.mapDerivedCategoryFactorsh]
  exact MorphismProperty.IsInvertedBy.of_comp _ _
    (Localization.inverts DerivedCategory.Qh _) _

end Functor

end CategoryTheory

end
