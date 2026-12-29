/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/IntegralLimitFinitePresentationFixedOnOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraFactorization
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralAlgebraFiniteColimitQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralAlgebraFiniteColimit
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeSubalgebras
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralFiniteSystemFixedOnOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationInUniversalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardAlgebraChartIntegral
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalizationAlgebraCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecFiniteFinitePresentation

/-!
# An integral morphism as a limit of finite morphisms of finite presentation, fixed over an open

Let `f : X ⟶ Y` be an integral morphism of algebraic spaces over `S`, with `Y` quasi-compact and
quasi-separated, and let `V ⊂ Y` be a quasi-compact open subspace such that `f⁻¹(V) ⟶ V` is finite
and of finite presentation. Then `X = lim X_i` is a directed limit of algebraic spaces
`f_i : X_i ⟶ Y` finite and of finite presentation over `Y`, such that `f⁻¹(V) ⟶ f_i⁻¹(V)` is an
isomorphism for every `i`.

## Main definitions

* `AlgebraicGeometry.Space.relativeSpecPointsπNatTrans`: The projections of the relative spectra of
  a diagram of algebras, as a natural transformation to the constant diagram on the base.

## References

* [Stacks Project, Tag 0GUM](https://stacks.math.columbia.edu/tag/0GUM)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 082C](https://stacks.math.columbia.edu/tag/082C)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_IntegralLimitFinitePresentationFixedOnOpen
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- The projections of the relative spectra of a diagram of algebras, as a natural transformation
to the constant diagram on the base. -/
@[simps]
def relativeSpecPointsπNatTrans {Y : AlgebraicSpaces B S hS} {I : Type*} [Category I]
    (E : I ⥤ AlgebraSheaf.{u, u} B S hS Y.1 Y.2) :
    E.op ⋙ relativeSpecPointsFunctor B S hS Y ⟶ (Functor.const Iᵒᵖ).obj Y.1 where
  app i := relativeSpecPointsπ B S hS (E.obj i.unop)
  naturality i j g := by
    change relativeSpecPointsMap B S hS (E.map g.unop) ≫ relativeSpecPointsπ B S hS _ =
      relativeSpecPointsπ B S hS _ ≫ 𝟙 _
    rw [relativeSpecPointsMap_comp_π, Category.comp_id]

end AlgebraicGeometry.Space

end
