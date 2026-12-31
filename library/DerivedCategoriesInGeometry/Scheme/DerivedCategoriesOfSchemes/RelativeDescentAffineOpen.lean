/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic

/-!
# The relative descent situation over an affine open of the fixed stage

In a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`, [Stacks, Tag 0DI6])
the scheme `S = lim Sᵢ` is a limit with affine transition morphisms, `X₀ ⟶ S₀` is flat of finite
presentation, `Xᵢ = Sᵢ ×_{S₀} X₀` and `X = S ×_{S₀} X₀`.  So `Xᵢ` and `X` are affine
over `X₀`, and the parts `Vᵢ` and `V` over an affine open `V₀` of `X₀` are affine schemes, whether
or not `Sᵢ` is affine.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.isAffineHom_baseProjection`: the projections
  `S ⟶ Sᵢ` are affine.
* `AlgebraicGeometry.RelativeDescentSituation.isAffineHom_toFixedStage`,
  `AlgebraicGeometry.RelativeDescentSituation.isAffineHom_limitToFixedStage`: the morphisms
  `Xᵢ ⟶ X₀` and `X ⟶ X₀` are affine.
* `AlgebraicGeometry.RelativeDescentSituation.isAffine_restrict_schemeAt`,
  `AlgebraicGeometry.RelativeDescentSituation.isAffine_restrict_limitScheme`: the stages `Vᵢ` and
  the limit `V` over an affine open of `X₀` are affine.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 01YX](https://stacks.math.columbia.edu/tag/01YX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe v u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

attribute [local implicit_reducible] restrict

/-! ### Affineness over the fixed stage -/

/-- The transition morphism `Sᵢ ⟶ S₀` of the inverse system is affine. -/
theorem isAffineHom_baseMap (i : D.LaterIndex) : IsAffineHom (D.baseMap i) :=
  D.descent.transition_affine _

/-- The projection `S ⟶ Sᵢ` from the limit of the inverse system is affine
([Stacks, Tag 01YX]). -/
theorem isAffineHom_baseProjection (i : D.LaterIndex) :
    IsAffineHom (D.descent.limitCone.π.app (op i.1)) := by
  have : Nonempty I := ⟨D.descent.base⟩
  have : ∀ {a b : Iᵒᵖ} (g : a ⟶ b), IsAffineHom (D.descent.system.map g) :=
    fun g ↦ D.descent.transition_affine g
  exact EventualLimit.isAffineHom_π_app D.descent.system D.descent.limitCone D.descent.isLimit _

/-- The first projection of a pullback along an affine morphism is affine. -/
private theorem isAffineHom_pullback_fst {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    (hg : IsAffineHom g) : IsAffineHom (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f g).flip hg

/-- The morphism `f_{i0} : Xᵢ ⟶ X₀` is affine. -/
theorem isAffineHom_toFixedStage (i : D.LaterIndex) : IsAffineHom (D.toFixedStage i) :=
  isAffineHom_pullback_fst _ _ (D.isAffineHom_baseMap i)

/-- The morphism `f₀ : X ⟶ X₀` is affine. -/
theorem isAffineHom_limitToFixedStage : IsAffineHom D.limitToFixedStage :=
  isAffineHom_pullback_fst _ _ (D.isAffineHom_baseProjection ⟨D.descent.base, le_refl _⟩)

/-- If the fixed stage `X₀` is affine, then so is every stage `Xᵢ`. -/
theorem isAffine_schemeAt_of_isAffine (h : IsAffine D.X₀.left) (i : D.LaterIndex) :
    IsAffine (D.schemeAt i) :=
  have := h
  have := D.isAffineHom_toFixedStage i
  isAffine_of_isAffineHom (D.toFixedStage i)

/-- If the fixed stage `X₀` is affine, then so is the limit `X`. -/
theorem isAffine_limitScheme_of_isAffine (h : IsAffine D.X₀.left) : IsAffine D.limitScheme :=
  have := h
  have := D.isAffineHom_limitToFixedStage
  isAffine_of_isAffineHom D.limitToFixedStage

/-! ### The situation restricted to an affine open of the fixed stage -/

variable (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀)

/-- The fixed stage of the situation restricted to an affine open `V₀` of `X₀` is affine. -/
theorem isAffine_restrict_X₀ : IsAffine (D.restrict V₀ hV₀.isCompact).X₀.left :=
  hV₀

/-- **The stages `Vᵢ = Sᵢ ×_{S₀} V₀` of the situation restricted to an affine open `V₀` of `X₀` are
affine.** -/
theorem isAffine_restrict_schemeAt (i : D.LaterIndex) :
    IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
  (D.restrict V₀ hV₀.isCompact).isAffine_schemeAt_of_isAffine (D.isAffine_restrict_X₀ V₀ hV₀) i

/-- **The limit `V = S ×_{S₀} V₀` of the situation restricted to an affine open `V₀` of `X₀` is
affine.** -/
theorem isAffine_restrict_limitScheme :
    IsAffine (D.restrict V₀ hV₀.isCompact).limitScheme :=
  (D.restrict V₀ hV₀.isCompact).isAffine_limitScheme_of_isAffine
    (D.isAffine_restrict_X₀ V₀ hV₀)

end AlgebraicGeometry.RelativeDescentSituation

end
