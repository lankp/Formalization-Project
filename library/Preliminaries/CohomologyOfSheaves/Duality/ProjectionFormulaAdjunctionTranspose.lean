/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaAdjunctionTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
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
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula

/-!
# The adjunction-tensor morphism and its transpose

Let `L ⊣ R` be an adjunction and `α : A ⋙ L ⟶ (L × L) ⋙ B` a morphism of bifunctors. The
adjunction-tensor morphism `CategoryTheory.adjunctionTensorMap` is the only morphism whose transpose
is the composite of `α` and the counit in the first argument of `B`.

## Main results

* `DCAG.AlgebraicGeometry.ProjectionFormula.eq_adjunctionTensorMap_of_map_comp_counit`: this
  uniqueness.

## References

* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace DCAG.AlgebraicGeometry.ProjectionFormula

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- A morphism `φ` whose image under `L`, followed by the counit of `L ⊣ R`, is the composite of `α`
and the counit in the first argument of `B` is the adjunction-tensor morphism. -/
theorem eq_adjunctionTensorMap_of_map_comp_counit (G : D) (H : C)
    (φ : A.obj (R.obj G, H) ⟶ R.obj (B.obj (G, L.obj H)))
    (hφ : L.map φ ≫ adj.counit.app (B.obj (G, L.obj H)) =
      α.app (R.obj G, H) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj H))) :
    adjunctionTensorMap adj A B α G H = φ := by
  apply (adj.homEquiv (A.obj (R.obj G, H)) (B.obj (G, L.obj H))).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hφ,
    map_adjunctionTensorMap_comp_counit]

end DCAG.AlgebraicGeometry.ProjectionFormula

end
