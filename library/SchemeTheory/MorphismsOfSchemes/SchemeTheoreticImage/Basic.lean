/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of the scheme-theoretic image

A commutative square
```
X ⟶ A
↓f   ↓g
Y ⟶ B
```
of schemes, with horizontal maps `x : X ⟶ A` and `y : Y ⟶ B`, induces a morphism
`x.image ⟶ y.image` of scheme-theoretic images: the kernel ideal of `y` is contained in the
kernel ideal of `x ≫ g = f ≫ y`, so the closed immersion `x.imageι ≫ g` factors through the
closed subscheme `y.image` of `B`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.imageMap` is the induced morphism of scheme-theoretic images.
* `AlgebraicGeometry.Scheme.Hom.imageIsoOfIsIso` is the resulting identification
  `x.image ≅ (x ≫ g).image` for `g` an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.imageMap_imageι` and
  `AlgebraicGeometry.Scheme.Hom.toImage_imageMap`: the two commutativities characterising
  `imageMap`.
* `AlgebraicGeometry.Scheme.Hom.isProper_imageMap`,
  `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_imageMap`,
  `AlgebraicGeometry.Scheme.Hom.isAffineHom_imageMap` and
  `AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_imageMap`: `imageMap` inherits properness,
  being a closed immersion, affineness and being locally of finite type from `g`.
* `AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType` and
  `AlgebraicGeometry.isNoetherian_image`: a scheme of finite type over a Noetherian scheme is
  Noetherian, and in particular the scheme-theoretic image of any morphism to a Noetherian
  scheme is Noetherian.

## Implementation notes

`imageMap` is defined by `AlgebraicGeometry.IsClosedImmersion.lift` against `y.imageι`, so
`imageMap_imageι` is `AlgebraicGeometry.IsClosedImmersion.lift_fac` and every identity between
`imageMap`s is proved by cancelling the monomorphism `y.imageι`.

## References

* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8)
* [Stacks Project, Tag 01R9](https://stacks.math.columbia.edu/tag/01R9), the induced morphism of
  scheme-theoretic images.
* [Stacks Project, Tag 01T6](https://stacks.math.columbia.edu/tag/01T6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- **Stacks 01T6, Noetherian case.** If `f : X ⟶ Y` is quasi-compact and locally of finite type
(that is, of finite type) and `Y` is Noetherian, then `X` is Noetherian. The locally Noetherian
case is `AlgebraicGeometry.isLocallyNoetherian_of_locallyOfFiniteType`. -/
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

/-- The morphism of scheme-theoretic images induced by a commutative square: for `x : X ⟶ A`,
`y : Y ⟶ B`, `f : X ⟶ Y` and `g : A ⟶ B` with `x ≫ g = f ≫ y`, the closed immersion
`x.imageι ≫ g` factors through the closed subscheme `y.image` of `B`. -/
@[stacks 01R9]
noncomputable def imageMap (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : x ≫ g = f ≫ y) : x.image ⟶ y.image :=
  IsClosedImmersion.lift y.imageι (x.imageι ≫ g) (by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
      Scheme.IdealSheafData.ker_subschemeι, ← Scheme.Hom.ker_comp, h]
    exact f.le_ker_comp y)

/-- The induced morphism `imageMap x y f g h` followed by the closed immersion `y.imageι` is
`x.imageι ≫ g`. -/
@[reassoc (attr := simp), stacks 01R9]
lemma imageMap_imageι (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : x ≫ g = f ≫ y) : imageMap x y f g h ≫ y.imageι = x.imageι ≫ g :=
  IsClosedImmersion.lift_fac _ _ _

/-- The morphism `x.toImage` followed by the induced morphism `imageMap x y f g h` is
`f ≫ y.toImage`. -/
@[reassoc (attr := simp), stacks 01R9]
lemma toImage_imageMap (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : x ≫ g = f ≫ y) : x.toImage ≫ imageMap x y f g h = f ≫ y.toImage := by
  rw [← cancel_mono y.imageι]
  simp [h]

section Properties

variable (x : X ⟶ A) (y : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B) (h : x ≫ g = f ≫ y)

/-- The induced morphism of scheme-theoretic images is proper if `g` is. -/
lemma isProper_imageMap [IsProper g] : IsProper (imageMap x y f g h) :=
  @IsProper.of_comp _ _ _ (imageMap x y f g h) y.imageι
    (by rw [imageMap_imageι]; infer_instance) _

/-- The induced morphism of scheme-theoretic images is affine if `g` is. -/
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
