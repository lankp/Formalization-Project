/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Extensionality for strict pseudofunctors

The structure isomorphisms `mapId` and `mapComp` of a strict pseudofunctor are `eqToIso`s, so a
strict pseudofunctor is determined by its values on objects, 1-morphisms and 2-morphisms.

## Main results

* `CategoryTheory.StrictPseudofunctor.ext_of_toPrelaxFunctor`: two strict pseudofunctors with
  the same underlying prelax functor are equal.
-/

public section

namespace CategoryTheory.StrictPseudofunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} {C : Type u₂} [Bicategory.{w₁, v₁} B] [Bicategory.{w₂, v₂} C]

/-- Two strict pseudofunctors with the same values on objects, 1-morphisms and 2-morphisms are
equal. -/
lemma ext_of_toPrelaxFunctor {F G : StrictPseudofunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  obtain ⟨⟨⟨F₀, mapId, mapComp⟩, map_id, hId⟩, map_comp, hComp⟩ := F
  obtain ⟨⟨⟨G₀, mapId', mapComp'⟩, map_id', hId'⟩, map_comp', hComp'⟩ := G
  obtain rfl : F₀ = G₀ := h
  obtain rfl : mapId = mapId' := funext fun b ↦ (hId b).trans (hId' b).symm
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    exact (hComp f g).trans (hComp' f g).symm
  rfl

end CategoryTheory.StrictPseudofunctor
