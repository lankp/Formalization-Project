/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/ContractingRationalCurves.lean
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
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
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
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic

/-!
# Modules of finite type with a vanishing stalk
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

variable {X Y : Scheme.{u}}

/-- A point lies outside the support of a sheaf of modules if and only if the stalk there is
zero. -/
theorem notMem_supp_iff_isZero_stalk {Z : Scheme.{u}} (M : Z.Modules) (z : Z) :
    z ∉ SheafOfModules.supp M ↔ IsZero (M.presheaf.stalk z) := by
  refine ⟨fun h ↦ AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩, fun h hz ↦ ?_⟩
  · have ha : ∀ a : M.presheaf.stalk z, a = 0 := fun a ↦ by
      by_contra hA
      exact h ⟨a, hA⟩
    rw [ha a, ha b]
  · have _ : Subsingleton (M.presheaf.stalk z) := AddCommGrpCat.isZero_iff_subsingleton.mp h
    obtain ⟨a, ha⟩ := hz
    exact ha (Subsingleton.elim (α := M.presheaf.stalk z) a 0)

/-- A module of finite type with zero stalk at a point vanishes on a neighbourhood of it. -/
theorem exists_isOpen_isZero_restrict_of_isZero_stalk {Z : Scheme.{u}} (M : Z.Modules)
    (hM : M.IsFiniteType) (z : Z) (h : IsZero (M.presheaf.stalk z)) :
    ∃ V : Z.Opens, z ∈ V ∧ IsZero ((Scheme.Modules.restrictFunctor V.ι).obj M) := by
  have _ : M.IsFiniteType := hM
  refine ⟨⟨(SheafOfModules.supp M)ᶜ, (SheafOfModules.isClosed_supp M).isOpen_compl⟩,
    (notMem_supp_iff_isZero_stalk M z).mpr h, ?_⟩
  refine isZero_of_forall_isZero_stalk _ fun w ↦ ?_
  exact IsZero.of_iso ((notMem_supp_iff_isZero_stalk M _).mp w.2)
    ((Scheme.Modules.restrictStalkNatIso _ w).app M)

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
