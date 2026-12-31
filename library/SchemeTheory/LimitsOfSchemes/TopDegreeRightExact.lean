/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Right exactness of the top derived functor

For an additive functor `F` and a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, the sequence
`R^n F(X₁) ⟶ R^n F(X₂) ⟶ R^n F(X₃)` is exact, and its last map is an epimorphism if `R^{n+1} F(X₁)`
vanishes.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.exact_and_epi_map_rightDerivedPlus_of_isZero`: the
  statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- For a short exact sequence `S`, the map `R^{n₀} F(X₂) ⟶ R^{n₀} F(X₃)` is an epimorphism if
`R^{n₀+1} F(X₁)` vanishes. -/
theorem epi_rightDerivedPlus_map_g_of_isZero (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₁ : IsZero ((F.rightDerivedPlus n₁).obj S.X₁)) :
    Epi ((F.rightDerivedPlus n₀).map S.g) :=
  ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_epi_shift_map_mor₂_iff _
      (F.rightDerivedFunctorPlus.map_distinguished _
        (DCAG.DerivedIndexing.singleTrianglePlus_distinguished hS)) n₀ n₁ h).2
    (h₁.eq_of_tgt _ _)

/-- For a short exact sequence `S`, the maps `R^n F(X₁) ⟶ R^n F(X₂) ⟶ R^n F(X₃)` compose to zero. -/
theorem rightDerivedPlus_map_f_comp_map_g (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℤ) :
    (F.rightDerivedPlus n).map S.f ≫ (F.rightDerivedPlus n).map S.g = 0 :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_comp _
    (F.rightDerivedFunctorPlus.map_distinguished _
      (DCAG.DerivedIndexing.singleTrianglePlus_distinguished hS)) n

/-- For an additive functor `F` and a short exact sequence,
`R^{n} F(X₁) ⟶ R^{n} F(X₂) ⟶ R^{n} F(X₃)` is exact in every degree. -/
theorem exact_map_rightDerivedPlus (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk ((F.rightDerivedPlus n).map S.f) ((F.rightDerivedPlus n).map S.g)
      (rightDerivedPlus_map_f_comp_map_g F hS n)).Exact :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_exact₂ _
    (F.rightDerivedFunctorPlus.map_distinguished _
      (DCAG.DerivedIndexing.singleTrianglePlus_distinguished hS)) n

/-- For a short exact sequence, `R^{n₀} F(X₁) ⟶ R^{n₀} F(X₂) ⟶ R^{n₀} F(X₃) ⟶ 0` is exact if
`R^{n₀+1} F(X₁)` vanishes. -/
theorem exact_and_epi_map_rightDerivedPlus_of_isZero (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₁ : IsZero ((F.rightDerivedPlus n₁).obj S.X₁)) :
    (ShortComplex.mk ((F.rightDerivedPlus n₀).map S.f) ((F.rightDerivedPlus n₀).map S.g)
        (rightDerivedPlus_map_f_comp_map_g F hS n₀)).Exact ∧
      Epi ((F.rightDerivedPlus n₀).map S.g) :=
  ⟨exact_map_rightDerivedPlus F hS n₀,
    epi_rightDerivedPlus_map_g_of_isZero F hS n₀ n₁ h h₁⟩

end General

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
