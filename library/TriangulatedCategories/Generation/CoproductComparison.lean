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
public import Preliminaries.DerivedCategories.CoproductComparison

/-!
# Coproducts under functors that invert the same comparison maps

A composite `F ⋙ H` preserves coproducts if `H` does and inverts the coproduct comparison maps of
`F` (AxiomMath's `CategoryTheory.Limits.sigmaComparison_comp`).  This file passes from one such
functor `H` to another which inverts the morphisms that `H` inverts.

## Main results

* `CategoryTheory.Limits.preservesColimitsOfShape_comp_of_isIso_map_imp`

## Tags

coproduct, comparison map, preserves colimits
-/

public section

namespace CategoryTheory.Limits

universe w

variable {A C D E E' : Type*} [Category* A] [Category* C] [Category* D] [Category* E] [Category* E']

/-- Let `G : A ⥤ C` and `U : C ⥤ D` be functors, and let `U` preserve coproducts.  If `H` inverts
every morphism which `H'` inverts, `U ⋙ H'` and `(G ⋙ U) ⋙ H'` preserve coproducts, and so does
`H`, then `(G ⋙ U) ⋙ H` preserves coproducts. -/
theorem preservesColimitsOfShape_comp_of_isIso_map_imp {J : Type w} [HasCoproductsOfShape J A]
    [HasCoproductsOfShape J C] [HasCoproductsOfShape J D] [HasCoproductsOfShape J E]
    [HasCoproductsOfShape J E'] (G : A ⥤ C) (U : C ⥤ D) (H : D ⥤ E) (H' : D ⥤ E')
    [PreservesColimitsOfShape (Discrete J) U] [PreservesColimitsOfShape (Discrete J) H]
    [PreservesColimitsOfShape (Discrete J) (U ⋙ H')]
    [PreservesColimitsOfShape (Discrete J) ((G ⋙ U) ⋙ H')]
    (h : ∀ {K L : D} (f : K ⟶ L), IsIso (H'.map f) → IsIso (H.map f)) :
    PreservesColimitsOfShape (Discrete J) ((G ⋙ U) ⋙ H) := by
  refine preservesColimitsOfShape_discrete_of_isIso_sigmaComparison _ fun X ↦ ?_
  have hX : IsIso (sigmaComparison H' fun j ↦ U.obj (G.obj (X j))) := by
    have h₁ : IsIso (sigmaComparison (U ⋙ H') fun j ↦ G.obj (X j)) := inferInstance
    rw [sigmaComparison_comp] at h₁
    exact IsIso.of_isIso_comp_right _ (H'.map (sigmaComparison U fun j ↦ G.obj (X j)))
  have := h _ (isIso_map_sigmaComparison_of_isIso_comp (G ⋙ U) H' X inferInstance hX)
  rw [sigmaComparison_comp]
  infer_instance

end CategoryTheory.Limits
