/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekFibreDimensionCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingBaseChange.FibreDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import SchemeTheory.Descent.FlatBaseChange

/-!
# Affine opens with a polynomial presentation

Let `f : X ⟶ Y` be a morphism of `FTS S`.  Every point of `X` has arbitrarily small affine open
neighbourhoods `U ⊆ f⁻¹(V)`, for `V ⊆ Y` affine open, such that `Γ(X, U)` is a quotient of a
polynomial ring over `Γ(Y, V)`.

## Main results

* `DCAG.Duality.exists_chart_presentation`: this statement.
-/

-- The locally small derived categories, which are not global instances.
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
/-- Let `x` be a point of `X` and `W` an open neighbourhood.  There are affine opens `U ⊆ W` and `V
⊆ Y` with `x ∈ U ⊆ f⁻¹(V)`, such that `Γ(X, U)` is a quotient of a polynomial ring in finitely many
variables over `Γ(Y, V)`. -/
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
