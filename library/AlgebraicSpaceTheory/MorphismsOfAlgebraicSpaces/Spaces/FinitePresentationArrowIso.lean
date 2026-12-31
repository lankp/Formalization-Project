/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationSliceGlueing/FppfMayerVietoris.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Comma.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.SubterminalRestriction

/-!
# Finite presentation under isomorphisms of the source and the target

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso`,
  `AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso`: a morphism isomorphic to one that is
  (locally) of finite presentation is (locally) of finite presentation.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (f' : X' ⟶ Y')

/-- A morphism is locally of finite presentation if a morphism isomorphic to it is. -/
theorem isLocallyOfFinitePresentation_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁]
    [IsIso e₂] (w : e₁ ≫ f' = f ≫ e₂) (hf : IsLocallyOfFinitePresentation B S hS f) :
    IsLocallyOfFinitePresentation B S hS f' := by
  rw [show f' = inv e₁ ≫ f ≫ e₂ from (IsIso.eq_inv_comp _).2 w]
  exact (holdsOnEveryEtaleChart_iso_comp_iff B S hS _ (inv e₁) (f ≫ e₂)).2
    ((holdsOnEveryEtaleChart_comp_iso_iff B S hS _ f e₂).2 hf)

/-- A morphism is of finite presentation if a morphism isomorphic to it is. -/
theorem isFinitePresentation_of_arrowIso (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') [IsIso e₁] [IsIso e₂]
    (w : e₁ ≫ f' = f ≫ e₂) (hf : IsFinitePresentation B S hS f) :
    IsFinitePresentation B S hS f' :=
  ⟨isLocallyOfFinitePresentation_of_arrowIso B S hS f f' e₁ e₂ w hf.1,
    isQuasiCompact_of_arrowIso B S hS f f' e₁ e₂ w hf.2.1,
    isQuasiSeparated_of_arrowIso B S hS f f' e₁ e₂ w hf.2.2⟩

end AlgebraicGeometry.Space

end
