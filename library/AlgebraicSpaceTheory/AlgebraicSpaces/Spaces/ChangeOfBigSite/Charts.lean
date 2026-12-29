/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAffine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSitePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteSmallEtale
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteUnconditional

/-!
# Charts of algebraic spaces under enlarging the big fppf site

Let `B ⊆ B'` be big fppf sites (`AlgebraicGeometry.IsContained`) and let
`G = AlgebraicGeometry.changeBigSite B B' h S hS` be the inverse image of Stacks 04W1, from
algebraic spaces over `S` on `B` to algebraic spaces over `S` on `B'`. This file records how
`G` interacts with the scheme charts of an algebraic space.

* `G` is the restriction of a left exact functor of sheaves, so it carries cartesian squares of
  algebraic spaces to cartesian squares.
* A point of `G X` with values in an object of `B'` whose scheme is small enough for `B` is the
  transport of a point of `X` (Stacks 04W1, the bijection `X(U) ≃ (G X)(U)`).
* A property of the represented base changes of a representable morphism `f` of algebraic
  spaces is reflected by `G`: every represented base change of `f` along a point of the smaller
  site is carried by `G` to a represented base change of `G f` with the same underlying
  morphism of schemes. In particular the transport of a chart is étale, or surjective, only if
  the chart is.

## Main results

* `AlgebraicGeometry.Space.isPullback_changeBigSite_map`: `G` preserves cartesian squares.
* `AlgebraicGeometry.Space.presheaf_of_presheaf_changeBigSite_map`: `G` reflects the
  properties of represented base changes of representable morphisms.

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- **Enlarging the big fppf site preserves cartesian squares of algebraic spaces.** The inverse
image of sheaves along the inclusion of sites is left exact, and the inclusion of sheaves into
presheaves both preserves and reflects fibre products. -/
theorem isPullback_changeBigSite_map {P X Y Z : AlgebraicSpaces B S hS} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback ((changeBigSite B B' h S hS).map fst).hom ((changeBigSite B B' h S hS).map snd).hom
      ((changeBigSite B B' h S hS).map f).hom ((changeBigSite B B' h S hS).map g).hom := by
  let hS' : B'.Contains S := largerContains h hS
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S hS'
  let i := inclusionOver h S hS
  let : i.IsContinuous J K :=
    (inclusionOver_isMorphismOfSites (τ := .fppf) B B' h S hS).toIsContinuous
  let : (i.sheafPushforwardContinuous (Type u) J K).IsRightAdjoint :=
    inclusionOver_sheafPushforwardContinuous_isRightAdjoint B B' h S hS
  let L := i.sheafPullback (Type u) J K
  let : PreservesFiniteLimits L :=
    inclusionOver_preservesFiniteLimits_sheafPullback B B' h S hS
  let sh : ∀ W : AlgebraicSpaces B S hS, Sheaf J (Type u) := fun W => ⟨W.obj, W.property.isSheaf⟩
  let fstS : sh P ⟶ sh X := ⟨fst.hom⟩
  let sndS : sh P ⟶ sh Y := ⟨snd.hom⟩
  let fS : sh X ⟶ sh Z := ⟨f.hom⟩
  let gS : sh Y ⟶ sh Z := ⟨g.hom⟩
  have hSq : IsPullback fstS sndS fS gS :=
    IsPullback.of_map_of_faithful (F := sheafToPresheaf J (Type u)) hpb
  exact (hSq.map L).map (sheafToPresheaf K (Type u))

/-- **Enlarging the big fppf site reflects the properties of represented base changes.** Let
`f : X ⟶ Y` be a representable morphism of algebraic spaces over `S` on the smaller site. If
every represented base change of `G f` has a property `P` of morphisms of schemes, then so does
every represented base change of `f`: a represented base change of `f` along a point of `Y` is
carried by `G` to the represented base change of `G f` along the transported point, which has
the same underlying morphism of schemes. -/
theorem presheaf_of_presheaf_changeBigSite_map (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (h' : MorphismProperty.presheaf (P.inverseImage
      (BigFppfOver.toScheme B' S (largerContains h hS))) ((changeBigSite B B' h S hS).map f).hom) :
    MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B S hS)) f.hom :=
  ⟨hf, fun _ _ g fst snd hpb =>
    h'.property _ _ _ (isPullback_changeBigSiteChart B B' h S hS f fst snd g hpb)⟩

end AlgebraicGeometry.Space

end
