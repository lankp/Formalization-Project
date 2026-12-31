/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.ObjectProperty.Comma
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite

/-!
# Presheaves on the big fppf site are locally small

## Main results

* `AlgebraicGeometry.locallySmall_presheaf_bigFppfOver`: the category of presheaves of `u`-small
  sets on the big fppf site of `S` is locally `u`-small.

## References

* [Stacks Project, Tag 05Y2](https://stacks.math.columbia.edu/tag/05Y2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v₁ u₁

namespace AlgebraicGeometry

/-- The category of presheaves of `u`-small sets on the big fppf site of `S` is locally `u`-small.
-/
theorem locallySmall_presheaf_bigFppfOver (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : LocallySmall.{u} ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  have := essentiallySmall_bigFppfOver B S hS
  locallySmall_of_faithful
    ((Functor.whiskeringLeft _ _ (Type u)).obj
      (equivSmallModel.{u} (BigFppfOver B S hS)).inverse.op)

end AlgebraicGeometry

end
