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
# A groupoid in algebraic spaces after enlarging the big fppf site

Let `B` be a big fppf site contained in a larger one `B'`, let `S` be a scheme of `B`, let `Bs`
be an algebraic space over `S` for `B`, and let `G = (U, R, s, t, c)` be a groupoid in algebraic
spaces over `Bs` (Stacks 043W). Write `f` for the morphism of sites that the inclusion
determines. This file constructs the groupoid in algebraic spaces
`(f⁻¹U, f⁻¹R, f⁻¹s, f⁻¹t, f⁻¹c)` over `f⁻¹Bs` on the larger site.

The structure maps are the images of those of `G`, the inverse image being a functor. The
content is the pointwise groupoid condition: a section of `f⁻¹U` over a test object of the
*larger* site has no description in terms of sections of `U`, so the condition cannot be
transported section by section. It is transported instead by internalizing it. A groupoid in
algebraic spaces is a groupoid *object* of the category of algebraic spaces — identity and
inverse as morphisms, and the groupoid laws as equations on generalized elements — and a
groupoid object transports along any functor carrying its two cartesian squares to cartesian
squares. The inverse image does, being left exact.

## Main results

* `AlgebraicGeometry.isPullback_hom_map_fibreProduct_changeBigSite` and
  `AlgebraicGeometry.isPullback_map_fibreProduct_changeBigSite`: the chosen fibre
  product of two morphisms of algebraic spaces stays cartesian after enlarging the big fppf
  site.

## No Stacks tag is placed here

Nothing here is hypothetical: the functor used throughout is
`AlgebraicGeometry.changeBigSite`, the inverse image *as a functor on algebraic spaces*, which
carries no hypothesis — quotients of étale equivalence relations are algebraic spaces by
`AlgebraicGeometry.Space.isAlgebraicSpace_quotient`. So the earlier reason for withholding an
attribute, that every declaration stood on a hypothesis the source does not have, no longer
applies.

An attribute is still withheld, for a purely mathematical reason. Stacks 04WX asserts a
*canonical equivalence* `[f⁻¹U/f⁻¹R] ≌ f⁻¹[U/R]` of stacks in groupoids over the enlarged site.
This file delivers the first step of its proof — that `(f⁻¹U, f⁻¹R, f⁻¹s, f⁻¹t, f⁻¹c)` is a
groupoid in algebraic spaces over `f⁻¹Bs`, which is what makes the left-hand side meaningful —
and nothing of the equivalence. The covering set of 04WX is therefore not met here, and an
attribute on one step of it would claim the equivalence. Nor does the construction carry a tag of
its own:
Stacks 04W1 is about algebraic spaces, not about groupoids in them, and the transport of the
groupoid structure is a step inside 04WX's proof rather than a separate assertion of the source.

What still blocks 04WX is its right-hand side `f⁻¹[U/R]`, the pullback of the quotient stack
along the morphism of sites; see the `## Main results` note of
`StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackChangeBigSite`.

## Implementation notes

The groupoid object of `G` has the chosen algebraic-space fibre products
`AlgebraicGeometry.AlgebraicSpaces.fiberProduct` as its objects of composable pairs and of
composable triples, so both cartesian squares are
`AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct` and neither has to be produced. Its
seven laws are proved one test object at a time, from
`Deformation.PointwiseGroupoid.toSetData` applied to the chosen pointwise groupoid there; the
section of a fibre product that a law speaks about is read as a composable pair of arrows
through `AlgebraicGeometry.pullbackToComposable`, which `AlgebraicGeometry.comp_hom_app_eq`
packages.

The identity and the inverse are *not* chosen out of the existence statements
`Deformation.existsUnique_identity` and `Deformation.existsUnique_inverse`: they are defined
pointwise, by `Deformation.GroupoidInFunctors.identity` and `Deformation.inverseArrow`, and only
their naturality is taken from those statements.

Left exactness of the inverse image is reached in three steps, as the type of a term built from
`h : AlgebraicGeometry.IsContained` is correct only at default transparency and so no equation
may be rewritten inside one: the presheaf fibre product square is lifted to sheaves on the
smaller site by full faithfulness of `CategoryTheory.sheafToPresheaf`, pushed along the inverse
image by `AlgebraicGeometry.inclusionOver_preservesFiniteLimits_sheafPullback`, and brought back
to algebraic spaces on the larger site by full faithfulness of `CategoryTheory.ObjectProperty.ι`.
For the same reason every proof past that point is a term rather than a rewrite.

## References

* [Stacks Project, Tag 022K](https://stacks.math.columbia.edu/tag/022K)
* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
* [Stacks Project, Tag 04WX](https://stacks.math.columbia.edu/tag/04WX)
* [Stacks Project, Tag 06K3](https://stacks.math.columbia.edu/tag/06K3)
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
