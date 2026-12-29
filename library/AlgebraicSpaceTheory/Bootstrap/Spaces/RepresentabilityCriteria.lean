/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentabilityCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Representability criteria for morphisms of presheaves on a big fppf site

Let `S` be a scheme contained in a big fppf site `B`. A morphism of presheaves on the big
fppf site of `S` is *representable by algebraic spaces*
(`AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces`) when every base change of it along
a morphism from a representable presheaf is an algebraic space, and such a morphism *has* a
property of morphisms of algebraic spaces (`AlgebraicGeometry.Space.HasProperty`) when every one
of those base changes, viewed as a morphism of algebraic spaces onto the representable presheaf,
has that property.

This file proves basic stability properties of these notions, and shows that quasi-affineness of
morphisms of algebraic spaces over `S` is fpqc local on the base, given effective descent for
quasi-affine morphisms along finite fpqc coverings of affine objects of the site.

## Main results

* `AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces.of_relativelyRepresentable`: a
  morphism representable by objects of the site is representable by algebraic spaces.
* `AlgebraicGeometry.Space.respectsIso_isQuasiAffineHom`: quasi-affineness of morphisms of
  algebraic spaces over `S` respects isomorphisms.

## References

* [Stacks Project, Tag 02YQ](https://stacks.math.columbia.edu/tag/02YQ)
* [Stacks Project, Tag 03XZ](https://stacks.math.columbia.edu/tag/03XZ)
* [Stacks Project, Tag 0AM1](https://stacks.math.columbia.edu/tag/0AM1)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
* [Stacks Project, Tag 02L7](https://stacks.math.columbia.edu/tag/02L7)
* [Stacks Project, Tag 0423](https://stacks.math.columbia.edu/tag/0423)
* [Stacks Project, Tag 041J](https://stacks.math.columbia.edu/tag/041J)
* [Stacks Project, Tag 041Y](https://stacks.math.columbia.edu/tag/041Y)
* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

/-! ### Morphisms representable by algebraic spaces -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of presheaves on the big fppf site of `S` which is representable by objects of
the site is representable by algebraic spaces. -/
theorem IsRepresentableByAlgebraicSpaces.of_relativelyRepresentable
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G}
    (ha : yoneda.relativelyRepresentable a) :
    IsRepresentableByAlgebraicSpaces B S hS a := fun _ ξ ↦
  (isAlgebraicSpace_yoneda B S hS (ha.pullback ξ)).of_iso
    (ha.isPullback ξ).flip.isoPullback

/-! ### Quasi-affineness respects isomorphisms -/

/-- Quasi-affineness of a morphism of presheaves on the big fppf site of `S` is unchanged by
precomposition with an isomorphism. -/
theorem IsQuasiAffineHom.iso_comp {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F' ⟶ F)
    [IsIso e] {f : F ⟶ G} (hf : IsQuasiAffineHom B S hS f) :
    IsQuasiAffineHom B S hS (e ≫ f) :=
  IsQuasiAffineHom.of_isPullback (g := 𝟙 G)
    (IsPullback.of_horiz_isIso (fst := e) (snd := e ≫ f) ⟨by simp⟩) hf

/-- Quasi-affineness of a morphism of presheaves on the big fppf site of `S` is unchanged by
postcomposition with an isomorphism. -/
theorem IsQuasiAffineHom.comp_iso {F G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (e : G ⟶ G') [IsIso e] (hf : IsQuasiAffineHom B S hS f) :
    IsQuasiAffineHom B S hS (f ≫ e) :=
  IsQuasiAffineHom.of_isPullback (g := inv e)
    (IsPullback.of_horiz_isIso (fst := 𝟙 F) (snd := f ≫ e) ⟨by simp⟩) hf

/-- Quasi-affineness of morphisms of algebraic spaces over `S` respects isomorphisms. -/
instance respectsIso_isQuasiAffineHom :
    MorphismProperty.RespectsIso
      (fun {X Y} (f : X ⟶ Y) => IsQuasiAffineHom B S hS f.hom :
        MorphismProperty (AlgebraicSpaces B S hS)) :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf => IsQuasiAffineHom.iso_comp e.hom.hom hf)
    (fun e _ hf => IsQuasiAffineHom.comp_iso e.hom.hom hf)

end AlgebraicGeometry.Space

end
