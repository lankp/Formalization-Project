/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/IdealSheafComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# The inverse image of a quasi-coherent ideal sheaf along an open immersion

Mathlib's `AlgebraicGeometry.Scheme.IdealSheafData` carries an idempotent commutative semiring
structure, in which the product of two ideal sheaves is computed ideal by ideal on affine opens,
and the inverse image `AlgebraicGeometry.Scheme.IdealSheafData.comap` along a morphism of schemes
is recorded as a monotone map, compatible with `⊥`, `⊤` and `⊔` but with nothing said about the
product. This file proves that along an *open immersion* the inverse image is also multiplicative,
hence a homomorphism of semirings, and that the inverse images along an affine open cover jointly
determine an ideal sheaf.

Both statements are false, or unavailable, for a general morphism: the inverse image of a product
of ideal sheaves along an arbitrary morphism is only contained in the product of the inverse
images, since already for rings one has `(K · L) · S ⊆ (K · S) · (L · S)` with equality requiring
the extension of scalars to behave like a localization.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.eq_of_comap_eq_of_iUnion_range_eq_univ`: two ideal
  sheaves with the same inverse image on every member of a cover by affine open subschemes are
  equal.

## Implementation notes

Mathlib computes the inverse image along an open immersion by
`AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion`: on an affine open `U`
of the source it is the `Ideal.comap` of the ideal on the image `f ''ᵁ U` along the ring
*isomorphism* `(f.appIso U).inv`. So the whole content at the level of schemes is that
`Ideal.comap` along a bijective ring homomorphism is multiplicative, which is
`Ideal.comap_mul_of_bijective`; that in turn holds because for a ring isomorphism `Ideal.comap`
is `Ideal.map` of the inverse (`Ideal.map_symm`), and `Ideal.map` is multiplicative for every
ring homomorphism. The product and the powers of ideal sheaves are definitionally the pointwise
product and powers of the ideals, so no lemma is needed to take the semiring operations through
`AlgebraicGeometry.Scheme.IdealSheafData.ideal`.

The cover in `eq_of_comap_eq_of_iUnion_range_eq_univ` is given by morphisms from affine schemes
rather than by affine opens, because that is the shape in which the charts of a glued scheme —
for instance the standard charts of a blowup — present themselves. The affine opens it feeds to
`AlgebraicGeometry.Scheme.IdealSheafData.ext_of_iSup_eq_top` are the images `g i ''ᵁ ⊤`.

No `@[stacks]` attribute is attached: these are statements about Mathlib's representation of a
quasi-coherent sheaf of ideals by its ideals on affine opens, not formalizations of a tagged
result.

## References

* [Stacks Project, Tag 01QX](https://stacks.math.columbia.edu/tag/01QX), quasi-coherent sheaves
  of ideals and their inverse images.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- **An ideal sheaf is determined by its inverse images on a cover by affine open subschemes.**
If the images of morphisms `g i : Z i ⟶ X` from affine schemes, each an open immersion, cover `X`,
and two ideal sheaves on `X` have the same inverse image along every `g i`, then they are
equal. -/
theorem eq_of_comap_eq_of_iUnion_range_eq_univ {ι : Type*} {Z : ι → Scheme.{u}}
    [∀ i, IsAffine (Z i)] (g : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (g i)]
    (hg : ⋃ i, Set.range (g i).base = Set.univ) {I J : X.IdealSheafData}
    (h : ∀ i, I.comap (g i) = J.comap (g i)) : I = J := by
  refine ext_of_iSup_eq_top
    (fun i => ⟨g i ''ᵁ ⊤, (isAffineOpen_top (X := Z i)).image_of_isOpenImmersion (g i)⟩)
    (SetLike.coe_injective ?_) fun i => ?_
  · simpa [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.coe_opensRange] using hg
  · have hi := congrArg (fun K : (Z i).IdealSheafData => K.ideal ⟨⊤, isAffineOpen_top _⟩) (h i)
    rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion] at hi
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((g i).appIso ⊤).inv).2 hi

end AlgebraicGeometry.Scheme.IdealSheafData
