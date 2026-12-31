/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage

/-!
# Fibre products of algebraic spaces on a larger big fppf site

## Main results

* `AlgebraicGeometry.Space.isPullback_changeBigSite_map`: the inverse image preserves fibre products
  of algebraic spaces.
* `AlgebraicGeometry.Space.presheaf_of_presheaf_changeBigSite_map`: a representable morphism has a
  property of morphisms of schemes if its inverse image has it.

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- The inverse image on a larger big fppf site preserves cartesian squares of algebraic spaces over
`S`. -/
theorem isPullback_changeBigSite_map {P X Y Z : AlgebraicSpaces B S hS} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback ((changeBigSite B B' h S hS).map fst).hom ((changeBigSite B B' h S hS).map snd).hom
      ((changeBigSite B B' h S hS).map f).hom ((changeBigSite B B' h S hS).map g).hom := by
  let J := overTopology .fppf B S hS
  let sh (W : AlgebraicSpaces B S hS) : Sheaf J (Type u) := ⟨W.obj, W.property.isSheaf⟩
  let sf {W W' : AlgebraicSpaces B S hS} (a : W ⟶ W') : sh W ⟶ sh W' := ⟨a.hom⟩
  have hSq : IsPullback (sf fst) (sf snd) (sf f) (sf g) :=
    IsPullback.of_map_of_faithful (F := sheafToPresheaf J (Type u)) hpb
  exact (hSq.map ((inclusionOver h S hS).sheafPullback (Type u) J
    (overTopology .fppf B' S (largerContains h hS)))).map (sheafToPresheaf _ (Type u))

/-- A representable morphism of algebraic spaces over `S` has a property `P` of morphisms of schemes
if its inverse image on a larger big fppf site has `P`. -/
theorem presheaf_of_presheaf_changeBigSite_map (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (h' : MorphismProperty.presheaf (P.inverseImage
      (BigFppfOver.toScheme B' S (largerContains h hS))) ((changeBigSite B B' h S hS).map f).hom) :
    MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B S hS)) f.hom :=
  ⟨hf, fun _ _ _ _ _ hpb ↦
    h'.property _ _ _ (isPullback_sheafPullbackChart_map X.property Y.property hpb)⟩

end AlgebraicGeometry.Space
