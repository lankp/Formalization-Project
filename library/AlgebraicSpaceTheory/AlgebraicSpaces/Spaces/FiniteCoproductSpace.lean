/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteCoproductSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSummand
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Preliminaries.Categories.Limits.VanKampenCoproducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.BigFppfOverTypeSheafification

/-!
# The clopen decomposition of a scheme by a section of a coproduct of sheaves

Let `F : I →` sheaves on the big fppf site of `S` be a family of algebraic spaces over `S`.
This file provides the decomposition machinery by which a morphism into a sheaf coproduct of
the `F i` is analysed summand by summand, and with it the two facts about a morphism out of a
coproduct of the site — surjectivity and étaleness — that are checked summand by summand.
`AlgebraicGeometry.isAlgebraicSpace_coproduct` is **Stacks 02WQ** itself and is proved
elsewhere, from the same geometric input and with no smallness hypothesis on the index type.

Everything rests on one geometric input, **Stacks 0F15**: each coproduct inclusion
`ι i : F i ⟶ G` is representable by morphisms which are simultaneously open and closed
immersions. Consequently a section `g : h_T ⟶ G` over a scheme `T` of the site cuts `T` into
clopen pieces `A i`, one for each summand, and because coproducts of sheaves of sets are
universal — the site is essentially small, so sheafification exists — those pieces exhibit
`h_T` as the *coproduct* of the `h_{A i}` (`exists_coproductDecomposition`). Pulling anything
back along `g` therefore decomposes it summand by summand
(`exists_isPullback_of_decomposition`), and the pieces are reassembled by the atlas
mechanism `AlgebraicGeometry.BigFppfOver.isColimit_yoneda_sigmaCofan`.

That decomposition is what makes the two conditions of Stacks 02WQ checkable: `h_T ×_G h_{T'}`
decomposes as the coproduct of the `h_{A i} ×_{F i} h_{B i}`, each representable by the
diagonal of `F i`, and `h_V ×_G h_T` decomposes as the coproduct of the
`h_{U i} ×_{F i} h_{A i}`, each surjective étale over `A i` by base change of the atlas of
`F i`.

## Implementation notes

The index type is arbitrary and is allowed to live in any universe. What the source calls the
requirement that `I` and the `F i` be "not too large" appears here as two hypotheses: the
clopen pieces of a scheme of the site are reassembled into an object of the site, which asks
that the index type be admissible for coproducts in the site
(`AlgebraicGeometry.BigFppfSite.AdmitsCoproductIndex`) and `u`-small. Every finite index type
is both.

Universality of coproducts of sheaves of sets at an arbitrary index type is
`CategoryTheory.isUniversalColimit_of_isColimit_sheafOfTypes`; Mathlib's
`CategoryTheory.FinitaryExtensive` gives only the finite case, which is why the arbitrary
index needs the former.

Two small bridges between sheaves and presheaves are isolated at the top of the file:
`AlgebraicGeometry.isPullback_sheaf_of_hom` (a square of sheaves cartesian in presheaves is
cartesian in sheaves, since the inclusion of sheaves is fully faithful, hence reflects
limits) and `AlgebraicGeometry.isPullback_hom_of_sheaf` (the converse, which needs a left
adjoint and so is stated for a site admitting sheafification). They are needed because
`CategoryTheory.MorphismProperty.presheaf` — the form in which `Stacks 025Y` records
surjectivity and étaleness of an atlas — lives in presheaves, whereas the coproduct `G` and
all the colimit arguments live in sheaves.

## References

* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
* [Stacks Project, Tag 0F15](https://stacks.math.columbia.edu/tag/0F15)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

/-! ### Cartesian squares of sheaves of sets -/

section SheafSquares

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {W X Y Z : Sheaf J (Type u)} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A square of sheaves of sets which is cartesian in presheaves is cartesian in sheaves: the
inclusion of sheaves into presheaves is fully faithful, hence reflects limits. -/
theorem isPullback_sheaf_of_hom (h : IsPullback fst.hom snd.hom f.hom g.hom) :
    IsPullback fst snd f g :=
  IsPullback.of_map (sheafToPresheaf J (Type u)) (Sheaf.hom_ext h.w) h

/-- A cartesian square of sheaves of sets is cartesian in presheaves, provided the site admits
sheafification: the inclusion of sheaves into presheaves is then a right adjoint. -/
theorem isPullback_hom_of_sheaf [HasSheafify J (Type u)] (h : IsPullback fst snd f g) :
    IsPullback fst.hom snd.hom f.hom g.hom :=
  h.map (sheafToPresheaf J (Type u))

end SheafSquares

/-! ### Sheafification and extensivity for the big fppf site of `S` -/

section Instances

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Sheaves of sets on the big fppf site of `S` admit sheafification, the site being
essentially small.

This is `AlgebraicGeometry.BigFppfOver.hasSheafify_type` of
`library/SchemeTheory/TopologiesOnSchemes/BigFppfOverTypeSheafification.lean`, which is where
the proof lives: that module is devoted to this statement, its import closure is 250 against
this file's 362, and importing it costs one module. The name here is kept as an alias. -/
theorem bigFppfOver_hasSheafify :
    HasSheafify (BigFppfOver.topology B S hS) (Type u) :=
  BigFppfOver.hasSheafify_type B S hS

end Instances

end AlgebraicGeometry

end
