/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/ChangeBigSiteGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpacesOfComposable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Categories.GroupoidInFunctors.Basic

/-!
# Fibre products of algebraic spaces after enlarging the big fppf site

Let `B` be a big fppf site contained in a larger one `B'` and `S` a scheme of `B`.  The inverse
image along the morphism of sites that the inclusion determines is the functor
`AlgebraicGeometry.changeBigSite` from algebraic spaces over `S` for `B` to those for `B'`.  It is
left exact, so it carries the fibre product of two morphisms of algebraic spaces to a cartesian
square.

## Main results

* `AlgebraicGeometry.isPullback_hom_map_fibreProduct_changeBigSite`: the statement above, for the
  underlying presheaves.

## Implementation notes

The presheaf fibre product square is lifted to sheaves on the smaller site by full faithfulness of
`CategoryTheory.sheafToPresheaf` and pushed along the inverse image by
`AlgebraicGeometry.inclusionOver_preservesFiniteLimits_sheafPullback`.

## References

* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS}

/-! ### Enlarging the big fppf site -/

section ChangeOfBigSite

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- The underlying presheaf square of the fibre product of two morphisms of algebraic spaces
stays cartesian after enlarging the big fppf site, the inverse image being left exact. -/
theorem isPullback_hom_map_fibreProduct_changeBigSite
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      ((changeBigSite B B' h S hS).map
        (ObjectProperty.homMk (pullback.fst f.hom g.hom) :
          AlgebraicSpaces.fiberProduct B S hS f g ⟶ X)).hom
      ((changeBigSite B B' h S hS).map
        (ObjectProperty.homMk (pullback.snd f.hom g.hom) :
          AlgebraicSpaces.fiberProduct B S hS f g ⟶ Y)).hom
      ((changeBigSite B B' h S hS).map f).hom
      ((changeBigSite B B' h S hS).map g).hom := by
  let hS' : B'.Contains S := largerContains h hS
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S hS'
  let i := inclusionOver h S hS
  let : i.IsContinuous J K :=
    (inclusionOver_isMorphismOfSites (τ := .fppf) B B' h S hS).toIsContinuous
  let : (i.sheafPushforwardContinuous (Type u) J K).IsRightAdjoint :=
    inclusionOver_sheafPushforwardContinuous_isRightAdjoint B B' h S hS
  let : HasSheafify J (Type u) := hasSheafify_overTopology B S hS
  let : HasSheafify K (Type u) := hasSheafify_overTopology B' S hS'
  let : PreservesFiniteLimits (i.sheafPullback (Type u) J K) :=
    inclusionOver_preservesFiniteLimits_sheafPullback B B' h S hS
  let toSheaf : AlgebraicSpaces B S hS ⥤ Sheaf J (Type u) :=
    ObjectProperty.lift _ (ObjectProperty.ι _) fun X => X.property.isSheaf
  have hJ : IsPullback
      (toSheaf.map (ObjectProperty.homMk (pullback.fst f.hom g.hom) :
        AlgebraicSpaces.fiberProduct B S hS f g ⟶ X))
      (toSheaf.map (ObjectProperty.homMk (pullback.snd f.hom g.hom) :
        AlgebraicSpaces.fiberProduct B S hS f g ⟶ Y))
      (toSheaf.map f) (toSheaf.map g) :=
    IsPullback.of_map_of_faithful (sheafToPresheaf J (Type u))
      (IsPullback.of_hasPullback f.hom g.hom)
  exact (hJ.map (i.sheafPullback (Type u) J K)).map (sheafToPresheaf K (Type u))

end ChangeOfBigSite

end AlgebraicGeometry

end
