/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekFibreDimensionCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekBounded
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Preliminaries.Fields.PurelyTranscendental
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFiniteAffineSpace
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts

/-!
# The fibre-dimension bound of Tag 0BV5 for the relative dualizing complex, unconditionally

This file proves [Stacks, Tag 0BV5]: `H^i(f^!𝒪_Y)_x ≠ 0 ⟹ -dim_x(X_y) ≤ i` for a morphism
`f : X ⟶ Y` of `FTS S`. The reduction to an affine chart
`DCAG.Duality.neg_fibreDim_le_of_nontrivial_stalk_homology_upperShriek` takes the affine-chart
description of `f^!𝒪_Y` at a chart through `x` as input; that description is proved, as
`DCAG.Duality.upperShriekStructureSheafCharts` ([Stacks, Tag 0BV2] for `𝒪_Y`), and the local
dimension `dim_x(X_y)` is a natural number because the fibre is of finite type over a field,
which `StacksFrontier/AlgebraicGeometry/Duality/UpperShriekFibreDimensionFinite.lean` adds.

## Main results

* `DCAG.Duality.exists_chart_presentation` — around every point there is an affine chart with
  a polynomial presentation, inside any neighbourhood.

The statement registered as [Stacks, Tag 0BV5], with `dim_x(X_y)` shown to be a natural number, is
`DCAG.Duality.exists_fibreDim_eq_and_neg_le_of_nontrivial_stalk_homology_upperShriek` in
`StacksFrontier/AlgebraicGeometry/Duality/UpperShriekFibreDimensionFinite.lean`.

## References

* [Stacks Project, Tag 0BV5](https://stacks.math.columbia.edu/tag/0BV5)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

attribute [local instance 5000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u w

namespace DCAG.Duality

open DerivedPushforward

section Shriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

omit [AlgebraicGeometry.IsNoetherian S] in
/-- Around every point of `X` there is an affine chart `U ⊆ f⁻¹(V)` with a polynomial
presentation of `Γ(Y, V) → Γ(X, U)`, inside any given open neighbourhood. -/
theorem exists_chart_presentation (x : X.left) (W : X.left.Opens) (hxW : x ∈ W) :
    ∃ (U : X.left.Opens) (_hU : IsAffineOpen U) (V : Y.left.Opens) (_hV : IsAffineOpen V)
      (hUV : U ≤ f.left ⁻¹ᵁ V), x ∈ U ∧ U ≤ W ∧
        Nonempty (Dualizing.PolynomialPresentation (f.left.appLE V U hUV).hom) := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y.left) (x := f.left.base x) (U := ⊤) (by simp)
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X.left) (x := x) (U := f.left ⁻¹ᵁ V ⊓ W)
      ⟨hxV, hxW⟩
  have hUV' : U ≤ f.left ⁻¹ᵁ V := hUV.trans inf_le_left
  have := locallyOfFiniteType_left f
  exact ⟨U, hU, V, hV, hUV', hxU, hUV.trans inf_le_right,
    Dualizing.nonempty_polynomialPresentation _ (f.left.finiteType_appLE hV hU hUV')⟩

end Shriek

end DCAG.Duality

end
