/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/More/FinitePart/GroupoidTranslate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.Set.Finite.Range
public import Preliminaries.Categories.GroupoidInFunctors.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.BaseChangeSquare
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.AlgebraicSpace
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.FppfSheaf
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.WithSection
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.PointwiseComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.SeparatedClosed
public import Mathlib.CategoryTheory.Elements

/-!
# The translation laws for the finite part of a groupoid

Let `(U, R, s, t, c, e, i)` be a groupoid in algebraic spaces over `B` whose source morphism is
separated and locally of finite type, and let `(U', Z_univ)` be the object space and the arrow
space of its finite part, Stacks 04RT. The target morphism of the finite part is the rule
`t' : (u, Z, z) ↦ (t ∘ z, c(Z, i ∘ z))`, so the three groupoid laws which mention `t'` — that the
target of a unit is its own object, that the target of an inverse is the source, and the cocycle
identity for the target of a composite — are *identities between pairs of Stacks 04PC*:

* `c(Z, i ∘ (e ∘ u)) = Z`,
* `c(c(Z, i ∘ z), i ∘ (i ∘ z)) = Z`,
* `c(Z₂, i ∘ (z₁ ∘ z₂)) = c(c(Z₂, i ∘ z₂), i ∘ z₁)`.

This file proves them, together with the compatibility of the translation with base change which
is what lets them be read at a scheme-valued point of `Z_univ`.

## Implementation notes

The base morphism of the translated pair is carried as a parameter `b` together with the equation
`z ≫ t = b`, rather than being fixed to `z ≫ t`. This is what makes the three laws equalities
rather than equalities-up-to-transport: the open subspace of a pair is a subfunctor of
`T ×_{b, U, s} R`, so two pairs whose base morphisms are merely *equal* have open subspaces of
different types, and the laws would need a dependent transport. With `b` a parameter the two
sides of each law can be presented over the same `b`, their open subspaces are subfunctors of the
same ambient fibre product, and the law becomes an equality of subfunctors. The intended instance
is `b = z ≫ t`, for which
`AlgebraicGeometry.GroupoidInAlgebraicSpaces.translatePair_eq_translatePairOf` identifies the two
translations.

With that in place each law reduces to an identity between the inverse translating morphisms
`c(-, z)` of Stacks 04RT, because the open subspace of a translation is by construction the
preimage of the original one along `c(-, z)` and the preimage of a preimage is the preimage of the
composite. Those identities are in turn the pointwise groupoid laws of the original groupoid:
`w ∘ e(s(w)) = w` for the unit, and associativity for the composite.

Base change of a pair is recorded here as an operation, `baseChangePair`, rather than only as the
relation that Stacks 04PE, part (2), supplies, so that the pair named at a scheme-valued point has
a name. Uniqueness of base change, which is what makes that legitimate, is
`FiniteOpenSubspace.IsBaseChangeAlong.unique`; it is the same argument as
`AlgebraicGeometry.Space.FiniteOpenSubspace.IsBaseChange.unique`, for a morphism of algebraic
spaces instead of a morphism of the site.

## References

* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 04PE](https://stacks.math.columbia.edu/tag/04PE)
* [Stacks Project, Tag 04RS](https://stacks.math.columbia.edu/tag/04RS)
* [Stacks Project, Tag 04RT](https://stacks.math.columbia.edu/tag/04RT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance AlgebraicGeometry.Space.hasPullbacks_presheaf_groupoidTranslate
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high)
    AlgebraicGeometry.Space.hasPullback_presheaf_groupoidTranslate
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

namespace AlgebraicGeometry.Space

/-- The base-change morphism of ambient fibre products is the identity on the `X` component. -/
theorem baseChangeAmbientMap_comp_snd (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y T T' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (a : T ⟶ Y) (h : T' ⟶ T) :
    baseChangeAmbientMap B S hS f a h ≫ pullback.snd a.hom f.hom =
      pullback.snd (h ≫ a).hom f.hom := by
  dsimp [baseChangeAmbientMap]
  rw [pullback.lift_snd]
  exact Category.comp_id _

end AlgebraicGeometry.Space

end
