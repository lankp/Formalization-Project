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
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Mathlib.RingTheory.LocalRing.Module
import Preliminaries.MoreOnAlgebra.Perfect.ProjectiveDimension

/-!
# Complexes over a field

An object of the derived category of a field, bounded and with finite-dimensional cohomology, is
isomorphic to a bounded complex of finite-dimensional vector spaces.

## Main results

* `DCAG.Perfect.exists_iso_Q_obj_of_isField`: the statement above.

## Tags

derived category, vector space, perfect complex
-/

public section

open CategoryTheory

namespace DCAG.Perfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- Over a field, a bounded object of the derived category with finite-dimensional cohomology is
isomorphic to a bounded complex of finite free modules. -/
theorem exists_iso_Q_obj_of_isField {k : Type u} [CommRing k] (hk : IsField k)
    {K : DerivedCategory (ModuleCat.{u} k)}
    (hK : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} k ↦ Module.Finite k X) K) :
    ∃ (P : CochainComplex (ModuleCat.{u} k) ℤ) (a b : ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i, Module.Finite k (P.X i) ∧ Module.Free k (P.X i)) ∧
        Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  let := hk.toField
  have hr : IsRegularRing k := inferInstance
  have hl : IsLocalRing k := inferInstance
  have hd : ringKrullDim k ≠ ⊤ := ringKrullDim_ne_top
  obtain ⟨P, a, b, h₁, h₂, h₃, h₄, e⟩ := isPerfect_of_isRegularRing hd hK
  exact ⟨P, a, b, h₁, h₂, fun i ↦ ⟨h₃ i, Module.free_of_flat_of_isLocalRing⟩, e⟩

end DCAG.Perfect
