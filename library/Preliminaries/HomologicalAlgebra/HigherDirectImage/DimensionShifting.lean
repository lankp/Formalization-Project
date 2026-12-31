/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImage/DimensionShifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Dimension shifting for higher direct images

## Main definitions

* `DCAG.AlgebraicGeometry.HigherDirectImage.pushforwardDeltaFunctor`: the higher direct images
  along a morphism of schemes as a `δ`-functor.
* `DCAG.AlgebraicGeometry.HigherDirectImage.rightDerivedShiftIso`: `R^q f_* ℱ₃ ≅ R^{q+1} f_* ℱ₁`
  for a short exact sequence whose middle term has no higher direct images in the degrees `q` and
  `q + 1`.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.DeltaFunctorShift

/-- The connecting morphism `F^q(X₃) ⟶ F^{q+1}(X₁)` of a `δ`-functor is an isomorphism if
`F^q(X₂)` and `F^{q+1}(X₂)` are zero. -/
theorem isIso_δ_of_isZero {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : CategoryTheory.DeltaFunctor A B) {S : ShortComplex A} (hS : S.ShortExact) (q : ℕ)
    (h₁ : IsZero ((F.functor q).obj S.X₂))
    (h₂ : IsZero ((F.functor (q + 1)).obj S.X₂)) :
    IsIso (F.δ hS q) := by
  have hmono : Mono (F.δ hS q) :=
    (F.exact_δ₁ hS q).mono_g (h₁.eq_of_src _ _)
  have hepi : Epi (F.δ hS q) :=
    (F.exact_δ₂ hS q).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end DCAG.DeltaFunctorShift

namespace DCAG.AlgebraicGeometry.HigherDirectImage

attribute [local instance 2000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The higher direct images along a morphism of schemes as a cohomological `δ`-functor. -/
def pushforwardDeltaFunctor : CategoryTheory.DeltaFunctor X.Modules Y.Modules :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (Scheme.Modules.pushforward f)

/-- The `q`-th functor of `pushforwardDeltaFunctor f` is the `q`-th right derived functor of the
direct image. -/
@[simp] theorem pushforwardDeltaFunctor_functor (q : ℕ) :
    (pushforwardDeltaFunctor f).functor q = (Scheme.Modules.pushforward f).rightDerived q :=
  rfl

/-- The connecting morphism `R^q f_* ℱ₃ ⟶ R^{q+1} f_* ℱ₁` is an isomorphism if `R^q f_* ℱ₂` and
`R^{q+1} f_* ℱ₂` are zero. -/
theorem isIso_pushforwardδ {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₁ : IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj S.X₂))
    (h₂ : IsZero (((Scheme.Modules.pushforward f).rightDerived (q + 1)).obj S.X₂)) :
    IsIso ((pushforwardDeltaFunctor f).δ hS q) :=
  DCAG.DeltaFunctorShift.isIso_δ_of_isZero (pushforwardDeltaFunctor f) hS q h₁ h₂

/-- The isomorphism `R^q f_* ℱ₃ ≅ R^{q+1} f_* ℱ₁` for a short exact sequence
`0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` with `R^q f_* ℱ₂ = R^{q+1} f_* ℱ₂ = 0`. -/
def rightDerivedShiftIso {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₁ : IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj S.X₂))
    (h₂ : IsZero (((Scheme.Modules.pushforward f).rightDerived (q + 1)).obj S.X₂)) :
    ((Scheme.Modules.pushforward f).rightDerived q).obj S.X₃ ≅
      ((Scheme.Modules.pushforward f).rightDerived (q + 1)).obj S.X₁ :=
  @asIso _ _ _ _ _ (isIso_pushforwardδ f hS q h₁ h₂)

end DCAG.AlgebraicGeometry.HigherDirectImage
