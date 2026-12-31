/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of the scheme-theoretic image

A commutative square `x ≫ g = f ≫ y` of schemes, with `x : X ⟶ A` and `y : Y ⟶ B`, induces a
morphism `x.image ⟶ y.image` of scheme-theoretic images.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.imageMap`: the induced morphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.imageMap_imageι`, `AlgebraicGeometry.Scheme.Hom.toImage_imageMap`:
  the two commutative squares.
* `AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType`: a scheme of finite type over a Noetherian
  scheme is Noetherian.

## References

* [Stacks Project, Tag 01R9](https://stacks.math.columbia.edu/tag/01R9)
* [Stacks Project, Tag 01T6](https://stacks.math.columbia.edu/tag/01T6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- **Stacks 01T6, Noetherian case.** A scheme of finite type over a Noetherian scheme is
Noetherian. -/
@[stacks 01T6 "Noetherian case: `f` quasi-compact and locally of finite type, `Y` Noetherian"]
lemma isNoetherian_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian Y] : IsNoetherian X :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  ⟨⟩

/-- A closed subscheme of a Noetherian scheme is Noetherian. -/
@[ega "I 6.1.4" "special case"]
lemma isNoetherian_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] [IsNoetherian Y] : IsNoetherian X :=
  isNoetherian_of_locallyOfFiniteType f

namespace Scheme.Hom

variable {X Y Z A B C : Scheme.{u}}

/-- **Stacks 01R9.** The morphism of scheme-theoretic images induced by a commutative square `x ≫ g
= f ≫ y`. -/
@[stacks 01R9]
noncomputable def imageMap (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : x ≫ g = f ≫ y) : x.image ⟶ y.image :=
  IsClosedImmersion.lift y.imageι (x.imageι ≫ g) (by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
      Scheme.IdealSheafData.ker_subschemeι, ← Scheme.Hom.ker_comp, h]
    exact f.le_ker_comp y)

/-- The morphism `imageMap x y f g h` followed by the inclusion of `y.image` is the inclusion of
`x.image` followed by `g`. -/
@[reassoc (attr := simp), stacks 01R9]
lemma imageMap_imageι (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : x ≫ g = f ≫ y) : imageMap x y f g h ≫ y.imageι = x.imageι ≫ g :=
  IsClosedImmersion.lift_fac _ _ _

/-- The morphism `x.toImage` followed by `imageMap x y f g h` is `f` followed by `y.toImage`. -/
@[reassoc (attr := simp), stacks 01R9]
lemma toImage_imageMap (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : x ≫ g = f ≫ y) : x.toImage ≫ imageMap x y f g h = f ≫ y.toImage := by
  rw [← cancel_mono y.imageι]
  simp [h]

section Properties

variable (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B) (h : x ≫ g = f ≫ y)

/-- The morphism of scheme-theoretic images is proper if `g` is. -/
lemma isProper_imageMap [IsProper g] : IsProper (imageMap x y f g h) :=
  @IsProper.of_comp _ _ _ (imageMap x y f g h) y.imageι
    (by rw [imageMap_imageι]; infer_instance) _

/-- The morphism of scheme-theoretic images is affine if `g` is. -/
lemma isAffineHom_imageMap [IsAffineHom g] : IsAffineHom (imageMap x y f g h) :=
  @IsAffineHom.of_comp _ _ _ (imageMap x y f g h) y.imageι
    (by rw [imageMap_imageι]; infer_instance) _

end Properties

end Scheme.Hom

/-- The scheme-theoretic image of a morphism to a Noetherian scheme is Noetherian. -/
instance isNoetherian_image {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian Y] :
    IsNoetherian f.image :=
  isNoetherian_of_isClosedImmersion f.imageι

end AlgebraicGeometry

end
