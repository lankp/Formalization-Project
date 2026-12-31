/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/RelativeLocalCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Open subschemes as objects of the big fppf site

An open immersion `A ⟶ T` of schemes, with `T` in the big fppf site over `S`, comes from a morphism
of the site.

## Main definitions

* `AlgebraicGeometry.Space.openSubobject`: the object of the site given by the source of an open
  immersion
* `AlgebraicGeometry.Space.openSubobjectHom`: its inclusion

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_yoneda_map`: open immersions of schemes in the site are
  open immersions of algebraic spaces

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The source of an open immersion `j : A ⟶ T` of schemes, as an object of the big fppf site over
`S`. -/
noncomputable def openSubobject (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) : BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage
    (show B.inclusion.obj
        (B.obj (@Scheme.size_lt_of_isOpenImmersion _ _ _ j hj T.left.property)) ⟶
      B.inclusion.obj T.left from j) ≫ T.hom)

/-- The open immersion `j : A ⟶ T` of schemes, as a morphism of the big fppf site over `S`. -/
noncomputable def openSubobjectHom (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) : openSubobject B S hS T j hj ⟶ T :=
  Over.homMk (B.inclusion.preimage
    (show B.inclusion.obj
        (B.obj (@Scheme.size_lt_of_isOpenImmersion _ _ _ j hj T.left.property)) ⟶
      B.inclusion.obj T.left from j))

/-- The scheme of `openSubobject B S hS T j hj` is the source of `j`. -/
theorem toScheme_obj_openSubobject (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    (BigFppfOver.toScheme B S hS).obj (openSubobject B S hS T j hj) = A := rfl

/-- The morphism of schemes of `openSubobjectHom B S hS T j hj` is `j`. -/
theorem toScheme_map_openSubobjectHom (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    (BigFppfOver.toScheme B S hS).map (openSubobjectHom B S hS T j hj) = j :=
  B.inclusion.map_preimage _

/-- A morphism of the big fppf site over `S` that is an open immersion of schemes is an open
immersion of algebraic spaces. -/
theorem isOpenImmersion_yoneda_map {A D : BigFppfOver B S hS} (j : A ⟶ D)
    (hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    IsOpenImmersion B S hS (yoneda.map j) :=
  have := inverseImage_isStableUnderBaseChange B S hS
    (P := @AlgebraicGeometry.IsOpenImmersion.{u}) inferInstance
  MorphismProperty.relative_map (F := yoneda) hj

/-- The inclusion of an open subscheme of an object of the site is an open immersion of algebraic
spaces. -/
theorem isOpenImmersion_yoneda_map_openSubobjectHom (T : BigFppfOver B S hS) {A : Scheme.{u}}
    (j : A ⟶ (BigFppfOver.toScheme B S hS).obj T)
    (hj : AlgebraicGeometry.IsOpenImmersion j) :
    IsOpenImmersion B S hS (yoneda.map (openSubobjectHom B S hS T j hj)) :=
  isOpenImmersion_yoneda_map B S hS _ ((toScheme_map_openSubobjectHom B S hS T j hj).symm ▸ hj)

end AlgebraicGeometry.Space

end
