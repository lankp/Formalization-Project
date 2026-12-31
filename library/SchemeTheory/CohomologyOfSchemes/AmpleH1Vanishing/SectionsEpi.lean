/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/SectionsEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Surjectivity from vanishing of the first derived functor

Let `F` be an additive left exact functor from an abelian category with enough injectives, and
`0 ⟶ A ⟶ B ⟶ C ⟶ 0` a short exact sequence.  If `R¹F(A) = 0`, then `F(B) ⟶ F(C)` is an epimorphism.

## Main results

* `DCAG.Cohomology.SectionsEpi.epi_map_g_of_isZero_rightDerived_one`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 010Q
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.Cohomology.SectionsEpi

universe u

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- Let `F` be additive and left exact, and `0 ⟶ A ⟶ B ⟶ C ⟶ 0` exact with `R¹F(A) = 0`.  Then
`F(B) ⟶ F(C)` is an epimorphism. -/
theorem epi_map_g_of_isZero_rightDerived_one (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsZero ((F.rightDerived 1).obj S.X₁)) : Epi (F.map S.g) := by
  set E := DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F
  have hδ : E.δ hS 0 = 0 := (show IsZero ((E.functor 1).obj S.X₁) from h₁).eq_of_tgt _ _
  have hepi : Epi ((F.rightDerived 0).map S.g) :=
    (ShortComplex.exact_iff_epi _ hδ).1 (E.exact_δ₁ hS 0)
  rw [← NatIso.naturality_1 F.rightDerivedZeroIsoSelf S.g]
  infer_instance

end General

end DCAG.Cohomology.SectionsEpi
