/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraImageSurjective/Sheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.Categories.Images.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.AlgebraImageSurjective.CommRing
public import SchemeTheory.ConstructionsOfSchemes.FiniteTypeSubalgebra.Coproducts

/-!
# A morphism of sheaves is locally surjective onto its image

The image of a morphism of sheaves is the sheafification of the image of presheaves.

## Main results

* `DCAG.AlgebraImageSurjective.sheaf_isLocallySurjective_factorThruImage`: the map onto the image is
  locally surjective if that of presheaves is.
* `DCAG.AlgebraImageSurjective.isLocallySurjective_factorThruImage_commRingCat` and
  `DCAG.AlgebraImageSurjective.isLocallySurjective_factorThruImage_topCatSheaf`: sheaves of
  commutative rings on a small site and on a topological space

## Implementation notes

`TopCat.Sheaf` is a definition with its own category instance, so instance search does not find what
is stated for `CategoryTheory.Sheaf`; hence the statements for it, and an explicit `IsIso`.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w w₂ v' u' v u

namespace DCAG.AlgebraImageSurjective

section Site

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type w₂} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]

/-- An isomorphism of sheaves is locally surjective; Mathlib's `Sheaf.isLocallySurjective_of_iso`
with an explicit hypothesis, for use with `TopCat.Sheaf`. -/
theorem sheaf_isLocallySurjective_of_isIso {F G : Sheaf J A} (f : F ⟶ G) (hf : IsIso f) :
    Sheaf.IsLocallySurjective f :=
  have := hf
  Sheaf.isLocallySurjective_of_iso f

/-- A morphism of sheaves is locally surjective onto its image if the underlying morphism of
presheaves is locally surjective onto its image. -/
theorem sheaf_isLocallySurjective_factorThruImage [HasSheafify J A] [HasImages (Cᵒᵖ ⥤ A)]
    [J.WEqualsLocallyBijective A] {F G : Sheaf J A} (ψ : F ⟶ G)
    (hpre : Presheaf.IsLocallySurjective J (factorThruImage ψ.hom)) :
    Sheaf.IsLocallySurjective (factorThruImage ψ) := by
  have := Functor.preservesMonomorphisms_of_adjunction (sheafificationAdjunction J A)
  have he : (ReflectiveImages.monoFactorisation (sheafificationAdjunction J A) ψ).e
      = inv ((sheafificationAdjunction J A).counit.app F)
        ≫ (presheafToSheaf J A).map (factorThruImage ψ.hom) := rfl
  have h1 : Sheaf.IsLocallySurjective ((presheafToSheaf J A).map (factorThruImage ψ.hom)) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).2 hpre
  have h2 : Sheaf.IsLocallySurjective
      (ReflectiveImages.monoFactorisation (sheafificationAdjunction J A) ψ).e := by
    rw [he]
    exact sheaf_isLocallySurjective_of_fac J rfl inferInstance h1
  have h : (ReflectiveImages.monoFactorisation (sheafificationAdjunction J A) ψ).e
      ≫ (IsImage.isoExt (ReflectiveImages.isImage (sheafificationAdjunction J A) ψ)
          (Image.isImage ψ)).hom = factorThruImage ψ := IsImage.e_isoExt_hom _ _
  exact sheaf_isLocallySurjective_of_fac J h h2 inferInstance

end Site

/-- A morphism of sheaves of commutative rings on a small site is locally surjective onto its
image. -/
theorem isLocallySurjective_factorThruImage_commRingCat {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {F G : Sheaf J CommRingCat.{u}} (ψ : F ⟶ G) :
    Sheaf.IsLocallySurjective (factorThruImage ψ) :=
  sheaf_isLocallySurjective_factorThruImage J ψ
    (presheaf_isLocallySurjective_factorThruImage J ψ.hom)

/-- A morphism of sheaves of commutative rings on a topological space is locally surjective onto its
image. -/
theorem isLocallySurjective_factorThruImage_topCatSheaf {X : TopCat.{u}}
    {F G : TopCat.Sheaf CommRingCat.{u} X} (ψ : F ⟶ G) :
    Sheaf.IsLocallySurjective (factorThruImage ψ) :=
  isLocallySurjective_factorThruImage_commRingCat (Opens.grothendieckTopology X) ψ

end DCAG.AlgebraImageSurjective
