/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekStructureSheafChartsPredicate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingBaseChange.FibreDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekChartModels

/-!
# Upper shriek on affine opens

Let `f : X ⟶ Y` be a morphism of schemes separated and of finite type over a Noetherian scheme.  On
affine opens `U ⊆ f⁻¹(V)` the complex `f^! E` is given by the upper shriek along `Γ(Y, V) → Γ(X, U)`
of a complex that gives `E` on `V` ([Stacks, Tag 0BV2]); the proof is
`DCAG.Duality.upperShriekCharts`. This file has the statement as a condition, for a chosen
compactification of `f`.

## Main definitions

* `DCAG.Duality.UpperShriekCharts`: the condition for an object `E` of `D_QCoh(𝒪_Y)`.
* `DCAG.Duality.UpperShriekStructureSheafCharts`: the condition for the structure sheaf.

## References

* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {X Y : AlgebraicGeometry.FTS S}
  (f : X ⟶ Y) (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- For affine opens `V` of `Y` and `U ⊆ f⁻¹(V)` of `X`, every polynomial presentation of `φ : Γ(Y,
V) → Γ(X, U)` and every complex `ω` that gives `E` on `V`, the complex `φ^! ω` gives `f^! E` on
`U`. -/
abbrev UpperShriekCharts (E : quasiCoherentDerivedCategory Y.left) : Prop :=
  ∀ (V : Y.left.Opens) (hV : IsAffineOpen V) (U : X.left.Opens) (hU : IsAffineOpen U)
    (hUV : U ≤ f.left ⁻¹ᵁ V) (p : Dualizing.PolynomialPresentation (f.left.appLE V U hUV).hom)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(Y.left, V)) _ _ (HasDerivedCategory.standard _)),
    IsTildeModelOnAnyModel E.obj V hV ω →
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        ((schemeShriek f j).obj E).obj ≅
      @Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
        (tilde.functor Γ(X.left, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ _ |>.obj
          (p.upperShriekFunctor.{u, u}.obj ω))

/-- For affine opens `V` of `Y` and `U ⊆ f⁻¹(V)` of `X`, and every polynomial presentation of `φ :
Γ(Y, V) → Γ(X, U)`, the complex `φ^! Γ(Y, V)` gives `f^! 𝒪_Y` on `U`. -/
abbrev UpperShriekStructureSheafCharts : Prop :=
  ∀ (V : Y.left.Opens) (_ : IsAffineOpen V) (U : X.left.Opens) (hU : IsAffineOpen U)
    (hUV : U ≤ f.left ⁻¹ᵁ V) (p : Dualizing.PolynomialPresentation (f.left.appLE V U hUV).hom),
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        (relativeDualizingComplexObj f j) ≅
      @Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
        (tilde.functor Γ(X.left, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ _ |>.obj
          (p.upperShriekFunctor.{u, u}.obj (structureModel (Y := Y) V)))

end DCAG.Duality
