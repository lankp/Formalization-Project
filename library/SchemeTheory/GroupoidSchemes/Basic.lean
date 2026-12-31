/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Groupoid schemes

A groupoid scheme over a scheme `S` consists of schemes of objects and arrows over `S`,
with source, target, composition, identity and inverse morphisms satisfying the groupoid
axioms on generalized points.

## Main definitions

* `DCAG.Groupoids.GroupoidScheme` is a groupoid object in schemes over a fixed scheme.

## References

* [Stacks Project, Tag 0231](https://stacks.math.columbia.edu/tag/0231)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

/-- A groupoid object in schemes over `S`.

The fields `identity` and `inverse` are included as data, although they are uniquely determined
by `source`, `target` and `comp`. -/
@[stacks 0231 "part (1): groupoid schemes"]
structure GroupoidScheme (S : Scheme.{u}) where
  /-- The scheme of objects, as a scheme over `S`. -/
  objects : Over S
  /-- The scheme of arrows, as a scheme over `S`. -/
  arrows : Over S
  /-- The source of an arrow. -/
  source : arrows ⟶ objects
  /-- The target of an arrow. -/
  target : arrows ⟶ objects
  /-- Composition of composable arrows.  The first projection is the arrow applied last. -/
  comp : pullback source target ⟶ arrows
  /-- The identity arrow at an object. -/
  identity : objects ⟶ arrows
  /-- The inverse of an arrow. -/
  inverse : arrows ⟶ arrows
  source_identity : identity ≫ source = 𝟙 objects
  target_identity : identity ≫ target = 𝟙 objects
  source_inverse : inverse ≫ source = target
  target_inverse : inverse ≫ target = source
  source_comp : comp ≫ source = pullback.snd source target ≫ source
  target_comp : comp ≫ target = pullback.fst source target ≫ target
  left_identity : ∀ (T : Over S) (f : T ⟶ arrows)
      (w : (f ≫ target ≫ identity) ≫ source = f ≫ target),
    pullback.lift (f ≫ target ≫ identity) f w ≫ comp = f
  right_identity : ∀ (T : Over S) (f : T ⟶ arrows)
      (w : f ≫ source = (f ≫ source ≫ identity) ≫ target),
    pullback.lift f (f ≫ source ≫ identity) w ≫ comp = f
  left_inverse : ∀ (T : Over S) (f : T ⟶ arrows)
      (w : (f ≫ inverse) ≫ source = f ≫ target),
    pullback.lift (f ≫ inverse) f w ≫ comp = f ≫ source ≫ identity
  right_inverse : ∀ (T : Over S) (f : T ⟶ arrows)
      (w : f ≫ source = (f ≫ inverse) ≫ target),
    pullback.lift f (f ≫ inverse) w ≫ comp = f ≫ target ≫ identity
  assoc : ∀ (T : Over S) (f g h : T ⟶ arrows)
      (wfg : f ≫ source = g ≫ target) (wgh : g ≫ source = h ≫ target)
      (w₁ : (pullback.lift f g wfg ≫ comp) ≫ source = h ≫ target)
      (w₂ : f ≫ source = (pullback.lift g h wgh ≫ comp) ≫ target),
    pullback.lift (pullback.lift f g wfg ≫ comp) h w₁ ≫ comp =
      pullback.lift f (pullback.lift g h wgh ≫ comp) w₂ ≫ comp

/-- The identity section of the source of a groupoid scheme, on underlying schemes. -/
@[stacks 0230 "the identity morphism is a section of the source"]
theorem identity_left_comp_source_left {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.identity.left ≫ G.source.left = 𝟙 G.objects.left := by
  rw [← Over.comp_left, G.source_identity, Over.id_left]

/-- The identity section of the target of a groupoid scheme, on underlying schemes. -/
@[stacks 0230 "the identity morphism is a section of the target"]
theorem identity_left_comp_target_left {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.identity.left ≫ G.target.left = 𝟙 G.objects.left := by
  rw [← Over.comp_left, G.target_identity, Over.id_left]

end DCAG.Groupoids

end
