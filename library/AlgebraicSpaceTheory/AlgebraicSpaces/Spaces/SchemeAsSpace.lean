/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeAsSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category

/-!
# Schemes as algebraic spaces

A scheme `U` over a scheme `S` is an algebraic space over `S`, namely the presheaf which it
represents on the big fppf site of `S`.

## Main definitions

* `AlgebraicGeometry.schemeSpace`: the algebraic space of a scheme over `S`.
* `AlgebraicGeometry.schemeSpaceMap`: the morphism of algebraic spaces of a morphism of schemes
  over `S`.
* `AlgebraicGeometry.schemeSpaceFunctor`: the functor from schemes over `S` to algebraic spaces
  over `S`.

## References

* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
* [Stacks Project, Tag 04U8](https://stacks.math.columbia.edu/tag/04U8)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space over `S` of a scheme over `S`: the presheaf which it represents. -/
def schemeSpace (U : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩

/-- The morphism of algebraic spaces over `S` of a morphism of schemes over `S`. -/
def schemeSpaceMap {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    schemeSpace U ⟶ schemeSpace V :=
  ObjectProperty.homMk (yoneda.map g)

/-- The morphism of presheaves of `schemeSpaceMap g` is the one which `g` represents. -/
theorem schemeSpaceMap_hom {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceMap g).hom = yoneda.map g := rfl

section Functor

variable (B) (S) (hS)

/-- The functor from the schemes over `S` of a big fppf site to the algebraic spaces over `S`. -/
def schemeSpaceFunctor : BigFppfOver B S hS ⥤ AlgebraicSpaces B S hS where
  obj U := schemeSpace U
  map g := schemeSpaceMap g
  map_id _ := ObjectProperty.hom_ext _ (yoneda.map_id _)
  map_comp _ _ := ObjectProperty.hom_ext _ (yoneda.map_comp _ _)

/-- On objects, `schemeSpaceFunctor` is the Yoneda embedding. -/
@[simp]
theorem schemeSpaceFunctor_obj_val (U : BigFppfOver B S hS) :
    ((schemeSpaceFunctor B S hS).obj U).1 = yoneda.obj U := rfl

/-- On morphisms, `schemeSpaceFunctor` is the Yoneda embedding. -/
@[simp]
theorem schemeSpaceFunctor_map_hom {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    ((schemeSpaceFunctor B S hS).map g).hom = yoneda.map g := rfl

end Functor

end AlgebraicGeometry
