/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SheafedSpaceLimits/ConeLiftAndBasePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Geometry.RingedSpace.SheafedSpace

/-!
# Lifting a cone of spaces to a cone of sheafed spaces, and pushing a sheaf along a base map

Two constructions on `SheafedSpace C`, both of them about base maps alone, that a *construction*
of a limiting cone of sheafed spaces over a given limiting cone of the spaces needs and that
`DCAG.Ch20.Sec16.Tag0A37Limit` does not offer.

The first lifts a cone.  A cone `c₀` of the spaces underlying a diagram `E` of sheafed spaces
becomes a cone over `E` itself by putting the constant sheaf at a terminal object on its vertex:
the sheaf component of each leg is then forced, and so is the cone identity.  The vertex sheaf is
useless, and that is the point.  `SheafedSpaceLimit.pullSystem` reads a cone of sheafed spaces
only through the base maps of its legs, so this lift makes the germ-model pullback system — whose
colimit is the sheaf one wants to put on the vertex — available over a cone of *spaces*, which is
what breaks the apparent circularity: the system has to exist before the sheaf that is its
colimit.

The second pushes a sheafed space forward along a map out of its space.  `pushSpace M b` carries
`b _* M.presheaf` on the target of `b`, and `pushDesc` turns a morphism `g : M ⟶ N` whose base map
*factors* as `b ≫ bb` into a morphism `pushSpace M b ⟶ N` with base map `bb`.  This is what
confines the base-map transport of the whole construction to a single place: a lift against a
limiting cone of spaces satisfies its factorization only propositionally, and `pushDesc` absorbs
that propositional equality into one `eqToHom` between two pushforwards along equal maps.

## Main definitions

* `SheafedSpaceLimit.pushSpace`, `SheafedSpaceLimit.pushMor`, `SheafedSpaceLimit.pushDesc`: the
  pushforward of a sheafed space along a map of its space, the canonical morphism into it, and
  the morphism out of it attached to a factorization of base maps.

## Implementation notes

The factorization `h : g.hom.base = b ≫ bb` that `pushDesc` consumes is a propositional equality,
and every proof here begins by substituting it: with the two base maps identified the `eqToHom` of
`pushDesc` is the identity by proof irrelevance, and what is left is a composite with identities in
a presheaf category.  That composite is *not* definitional — `Category.comp_id` in a functor
category is componentwise `Category.comp_id` in the target — so each proof ends with a term-mode
composite of `Category.comp_id`, read at one open through `NatTrans.ext`.

The rewriting tactics cannot be used for that last step.  The goals mention `pushSpace` and
`pushDesc`, which are `def`s; once `dsimp` has unfolded them the target is no longer type-correct
at the transparency level at which `rw` and `simp` match, and the `eqToHom` they would have to see
becomes invisible to them — `rw [eqToHom_map]` reports that its own pattern does not occur in a
target that visibly contains it.  Term mode has no such restriction, since `exact` checks
definitional equality at full transparency.

Two definitional facts of `TopCat` are used silently and are worth naming.  Associativity and the
right unit law hold by `rfl` there, because composition is composition of the underlying functions;
that is why the two base maps of `pushDesc_comp`, `(b ≫ bb) ≫ g'.hom.base` and
`b ≫ bb ≫ g'.hom.base`, need no transport between them, and why `pushMor` followed by a morphism
with base map `𝟙` has base map `b` on the nose.

## References

* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe v u w

namespace DCAG.Cohomology.SpectralLimit.SheafedSpaceLimit

/-! ### Pushing the sheaf on a sheafed space forward along a map of its base -/

section Push

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} (M : SheafedSpace.{u, v, w} C)
  (b : (M : TopCat.{w}) ⟶ X)

/-- The space `X`, carrying the pushforward along `b` of the sheaf of `M`.  The sheaf condition is
`TopCat.Sheaf.pushforward_sheaf_of_sheaf`. -/
def pushSpace : SheafedSpace.{u, v, w} C where
  carrier := X
  presheaf := b _* M.presheaf
  IsSheaf := TopCat.Sheaf.pushforward_sheaf_of_sheaf b M.IsSheaf

/-- The canonical morphism `M ⟶ pushSpace M b`: the base map is `b`, and the sheaf component is
the identity, the target sheaf being the pushforward itself. -/
def pushMor : M ⟶ pushSpace M b :=
  InducedCategory.homMk { base := b, c := 𝟙 _ }

end Push

end DCAG.Cohomology.SpectralLimit.SheafedSpaceLimit

end
