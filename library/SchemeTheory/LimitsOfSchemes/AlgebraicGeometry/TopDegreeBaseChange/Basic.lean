/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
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
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness

/-!
# Base change in top degree: the situation

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation`: a morphism whose higher direct images of
  quasi-coherent modules vanish above a degree `d`, with a cartesian base-change square.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DCAG.AlgebraicGeometry

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The standing situation for top-degree base change: a morphism `f : X ⟶ Y` of quasi-compact
quasi-separated schemes whose higher direct images of quasi-coherent modules vanish above the degree
`d`, together with a cartesian base-change square. -/
structure TopDegreeBaseChangeSituation where
  /-- The source scheme. -/
  X : Scheme.{u}
  /-- The target scheme. -/
  Y : Scheme.{u}
  /-- The original morphism. -/
  f : X ⟶ Y
  /-- The degree above which all higher direct images vanish. -/
  d : ℕ
  /-- The source is quasi-compact. -/
  isCompact_X : CompactSpace X
  /-- The source is quasi-separated. -/
  isQuasiSeparated_X : QuasiSeparatedSpace X
  /-- The target is quasi-compact. -/
  isCompact_Y : CompactSpace Y
  /-- The target is quasi-separated. -/
  isQuasiSeparated_Y : QuasiSeparatedSpace Y
  /-- Above `d`, every quasi-coherent module has zero higher direct image. -/
  vanishes_above : ∀ (i : ℤ), (d : ℤ) < i → ∀ (F : X.Modules),
    F.IsQuasicoherent →
      IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj F)
  /-- The source of the base-changed morphism. -/
  X' : Scheme.{u}
  /-- The target of the base-changed morphism. -/
  Y' : Scheme.{u}
  /-- The upper horizontal morphism in the base-change square. -/
  g' : X' ⟶ X
  /-- The base-changed morphism. -/
  f' : X' ⟶ Y'
  /-- The lower horizontal morphism in the base-change square. -/
  g : Y' ⟶ Y
  /-- The displayed base-change square is cartesian. -/
  isPullback : IsPullback g' f' f g

end

end DCAG.AlgebraicGeometry
