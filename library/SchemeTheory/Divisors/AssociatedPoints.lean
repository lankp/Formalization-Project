/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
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
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Associated points of a sheaf of modules

A point `x` of a scheme `X` is associated to an `𝒪_X`-module `F` if the maximal ideal of `𝒪_{X, x}`
is an associated prime of `F_x`.

## Main definitions

* `DCAG.Divisors.IsAssociatedPoint`: the predicate.
* `DCAG.Divisors.associatedPoints`: the set `Ass(F)`.
* `DCAG.Divisors.schemeAssociatedPoints`: the set `Ass(X)`, for the structure sheaf.

## Main results

* `DCAG.Divisors.isAssociatedPoint_iff`, `DCAG.Divisors.isAssociatedPoint_iff_annihilator_span_eq`:
  some element of the stalk has the maximal ideal as annihilator.
* `DCAG.Divisors.IsAssociatedPoint.nontrivial`: the stalk at an associated point is nonzero.

## References

* [Stacks Project, Tag 02OJ](https://stacks.math.columbia.edu/tag/02OJ)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- A point `x` is *associated* to an `𝒪_X`-module `F` when the maximal ideal of the local ring
`𝒪_{X, x}` is an associated prime of the stalk `F_x`. -/
@[stacks 02OJ "part (1)"]
abbrev IsAssociatedPoint (F : X.Modules) (x : X) : Prop :=
  IsStrictlyAssociatedPrime (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- The set `Ass(F)` of points associated to an `𝒪_X`-module `F`. -/
@[stacks 02OJ "part (2)"]
abbrev associatedPoints (F : X.Modules) : Set X := {x | IsAssociatedPoint F x}

/-- Membership in the associated points of a sheaf of modules is the associated point
predicate. -/
@[simp]
theorem mem_associatedPoints_iff (F : X.Modules) (x : X) :
    x ∈ associatedPoints F ↔ IsAssociatedPoint F x :=
  Iff.rfl

/-- The associated points `Ass(X)` of a scheme `X` are the associated points of its structure
sheaf. -/
@[stacks 02OJ "part (3)"]
abbrev schemeAssociatedPoints (X : Scheme.{u}) : Set X :=
  associatedPoints (SheafOfModules.unit X.ringCatSheaf)

/-- A point is associated to a scheme exactly when it is associated to the structure
sheaf. -/
@[simp]
theorem mem_schemeAssociatedPoints_iff (X : Scheme.{u}) (x : X) :
    x ∈ schemeAssociatedPoints X ↔
      IsAssociatedPoint (SheafOfModules.unit X.ringCatSheaf) x :=
  Iff.rfl

/-- A point `x` is associated to `F` exactly when some element of the stalk `F_x` has colon ideal
the maximal ideal. -/
theorem isAssociatedPoint_iff {F : X.Modules} {x : X} :
    IsAssociatedPoint F x ↔
      ∃ m : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x,
        (⊥ : Submodule (X.presheaf.stalk x)
              (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)).colon
            (Submodule.span (X.presheaf.stalk x) {m}) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
  ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- A point is associated to `F` exactly when some element of the stalk `F_x` generates a
submodule whose annihilator is the maximal ideal. -/
theorem isAssociatedPoint_iff_annihilator_span_eq {F : X.Modules} {x : X} :
    IsAssociatedPoint F x ↔
      ∃ m : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x,
        (Submodule.span (X.presheaf.stalk x) {m}).annihilator =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  simp only [isAssociatedPoint_iff, Submodule.bot_colon]

/-- The stalk of `F` at an associated point is nontrivial. -/
theorem IsAssociatedPoint.nontrivial {F : X.Modules} {x : X} (h : IsAssociatedPoint F x) :
    Nontrivial (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) := by
  obtain ⟨m, hm⟩ := isAssociatedPoint_iff.mp h
  refine ⟨m, 0, fun hm0 ↦ (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top ?_⟩
  rw [← hm, hm0, Submodule.span_zero_singleton, Submodule.colon_bot]

end DCAG.Divisors

end
