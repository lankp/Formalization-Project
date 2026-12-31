/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekDualizingComplexOfCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts

/-!
# The upper shriek functor and dualizing complexes

Let `S` be a Noetherian scheme and `f : X ⟶ Y` a morphism of `FTS S`.  If `K` is a dualizing
complex on `Y`, then `f^! K` is a dualizing complex on `X`.

## Main results

* `DCAG.Duality.isDualizingComplex_upperShriek_obj`: this statement, [Stacks, Tag 0AA3].

## References

* [Stacks Project, Tag 0AA3](https://stacks.math.columbia.edu/tag/0AA3)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

open ChartCompactification DCAG.Duality.ProjectiveSpace AlgebraicGeometry.ProjectiveSpace
  DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)
  (j : CompactificationOf (Over.mk f.left))

/-- If the algebraic upper shriek gives `f^! E` on affine opens for every polynomial presentation,
it does so for one, at every model of the derived category. -/
theorem UpperShriekCharts.hasUpperShriekCharts {E : quasiCoherentDerivedCategory Y.left}
    (h : UpperShriekCharts f j E) :
    HasUpperShriekCharts f.left E.obj ((schemeShriek f j).obj E).obj := by
  intro U hU V hV hUV ω hω
  obtain ⟨p⟩ := Dualizing.nonempty_polynomialPresentation _ (f.left.finiteType_appLE hV hU hUV)
  obtain ⟨e⟩ := h V hV U hU hUV p ω hω
  exact ⟨p, ⟨DCAG.Injectives.isoOfTargetModelIso.{u} U.toScheme.Modules
    (Scheme.Modules.restrictFunctor U.ι)
    (hd₂ := HasDerivedCategory.standard (ModuleCat.{u} Γ(X.left, U)))
    (tilde.functor Γ(X.left, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) _ _ e⟩⟩

/-- **Stacks Project, Tag 0AA3.** Let `S` be Noetherian and `f : X ⟶ Y` a morphism of `FTS S`.  If
`K` is a dualizing complex on `Y`, then `f^! K` is one on `X`, for every compactification of `f`.
-/
@[stacks 0AA3]
theorem isDualizingComplex_upperShriek_obj
    (K : quasiCoherentDerivedCategory Y.left) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((schemeShriek f j).obj K).obj :=
  isDualizingComplex_of_isTildeModelOn_upperShriekFunctor f.left K.obj _
    (UpperShriekCharts.hasUpperShriekCharts f j
      (upperShriekCharts f j K (isBoundedBelow_of_isDualizingComplex _ hK))) hK

/-- A separated morphism of finite type `f : X ⟶ S`, as a morphism of `FTS S` from `X` to `S`. -/
abbrev ftsHomToBase {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] : FTS.mk f ⟶ FTS.mk (𝟙 S) :=
  MorphismProperty.Over.homMk f (Category.comp_id f) trivial

end DCAG.Duality

end
