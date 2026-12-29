/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SubspaceImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Subfunctor.Image
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Images of subfunctors along a monomorphism

Mathlib's `CategoryTheory.Subfunctor.image` is the pointwise image, so for a monomorphism
`f : F ⟶ F'` of type-valued functors the image of a subfunctor `Z` of `F` is a faithful copy of
`Z` inside `F'`. This file records the comparison morphism `Z.toFunctor ⟶ (Z.image f).toFunctor`
as a morphism with a body — the factorization of `Z.ι ≫ f` through its range, which is the image
— and proves that it is an isomorphism when `f` is a monomorphism, so that properties of
`Z.ι ≫ f` transport to the inclusion of the image.

Alongside it are the two compatibilities an image subfunctor has with inverse images: the
Beck–Chevalley equality saying that image and inverse image commute across a cartesian square,
and the fact that taking the image along a monomorphism is injective on subfunctors.

## Implementation notes

The comparison morphism is `CategoryTheory.Subfunctor.lift` of `Z.ι ≫ f`, available because the
range of `Z.ι ≫ f` is the image of `Z`; it is therefore a construction rather than a choice of an
isomorphism from an existence statement, and `CategoryTheory.Subfunctor.toImage_ι` holds by
definition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor contained in the range of a morphism is the image of its inverse image. -/
theorem image_preimage_eq_of_le_range (Z : Subfunctor F') (f : F ⟶ F')
    (hZ : Z ≤ Subfunctor.range f) : (Z.preimage f).image f = Z := by
  ext T z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    obtain ⟨x, hx⟩ := hZ T hz
    exact ⟨x, by rwa [← hx] at hz, hx⟩

/-- For a monomorphism `f` and a subfunctor of its target contained in its range, the morphism
from the inverse image of that subfunctor to the subfunctor itself is an isomorphism. -/
theorem isIso_fromPreimage_of_le_range (Z : Subfunctor F') (f : F ⟶ F') [Mono f]
    (hZ : Z ≤ Subfunctor.range f) : IsIso (Z.fromPreimage f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ Subtype.ext (injective_of_mono (f.app T) (congrArg Subtype.val h)),
    fun z ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := (image_preimage_eq_of_le_range Z f hZ).ge T z.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩

end CategoryTheory.Subfunctor

end
