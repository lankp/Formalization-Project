/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFinitenessDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteriaRepresentable03ZQ
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FpqcCoverings
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import SchemeTheory.PropertiesOfSchemes.LocallyProjective

/-!
# Base change of étale charts along a representable morphism

## Main definitions

* `AlgebraicGeometry.Space.baseChangeChart`: the étale chart `V ×_Y X` of `X` for an étale chart
  `V` of `Y` and a representable morphism `X ⟶ Y`.

## Main results

* `AlgebraicGeometry.Space.isSurjective_smallBaseChange_obj_hom`: the base change of a surjective
  étale chart is surjective.
-/

@[expose] public section

open CategoryTheory

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A finite morphism of algebraic spaces is representable. -/
theorem relativelyRepresentable_hom_of_isFinite {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsFinite B S hS f.hom) : yoneda.relativelyRepresentable f.hom :=
  relativelyRepresentable_of_isFinite B S hS X.2.isSheaf Y.2.isSheaf hf

/-- The étale chart `V ×_Y X` of `X`, for an étale chart `V` of `Y` and a representable morphism
`f : X ⟶ Y`. -/
noncomputable abbrev baseChangeChart {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallEtaleRingedSite B S hS X.1 X.2).C :=
  (smallBaseChange B S hS f hrep).obj V

/-- The base change of a surjective étale chart along a representable morphism is surjective. -/
theorem isSurjective_smallBaseChange_obj_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsSurjective B S hS V.1.hom) :
    IsSurjective B S hS (baseChangeChart B S hS f hrep V).1.hom := by
  intro z
  obtain ⟨x, hx⟩ := hV (pointsMap B S hS X.1 f.hom z)
  obtain ⟨w, hw, -⟩ :=
    exists_points_of_isPullback B S hS (hrep.isPullback V.1.hom) z x hx.symm
  exact ⟨w, hw⟩

end AlgebraicGeometry.Space

end
