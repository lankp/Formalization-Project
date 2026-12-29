/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/FullOnFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.Descent.AssociatedModule.EssentialImage

/-!
# Fullness of the associated-module functor on free modules

`AlgebraicGeometry.BigFppfOver.IsFullOnFree` is the one input of Stacks 03DX (1) that
`SchemeTheory.Descent.AssociatedModule.EssentialImage` leaves as a hypothesis:
every morphism `𝓕^a ⟶ 𝓖^a` between the associated modules of two free `𝒪_S`-modules comes from a
morphism `𝓕 ⟶ 𝓖` of free `𝒪_S`-modules.  This file reduces it to a single statement about
*sections*.

The reduction is formal.  A morphism out of a free sheaf of modules is a family of sections of
the target (`SheafOfModules.freeHomEquiv`), so a morphism `u : M ⟶ N` through which every
morphism from a free module factors is exactly one that is surjective on sections.  Applying
this to the unit `𝓕 ⟶ (𝓕^a)|_{S_Zar}` of the adjunction between the associated-module functor
and restriction, and using that the adjunction bijection carries `β ↦ β^a` to
`β ↦ β ≫ unit`, turns fullness on free modules into surjectivity of the unit on global
sections.

## Main results

* `SheafOfModules.pullback_additive`: the pullback of sheaves of modules along a morphism of
  ringed sites is an additive functor, hence preserves finite coproducts.  Additivity of the
  pushforward, which this deduces it from, is already in the tree at
  `library/Preliminaries/ModulesOnSites/OverFunctorExact.lean`.

## Implementation notes

Everything here is stated for `τ = fppf` only, as in
`SchemeTheory.Descent.AssociatedModule.Functor`: the morphism of ringed sites
whose pullback is `𝓕 ↦ 𝓕^a` is built on `AlgebraicGeometry.BigFppfOver.structureSheaf`, which
exists in the library only for the localized fppf topology.

Nothing here is tagged: the reduction is an implication, not one of the clauses of Stacks 03DX.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace SheafOfModules

section Additive

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

-- `SheafOfModules.pushforward_additive`, the additivity of the pushforward, is **not** declared
-- here: it is already in the library at
-- `library/Preliminaries/ModulesOnSites/OverFunctorExact.lean:95`, at the same generality,
-- and that module is imported above. Redeclaring it here would make
-- the fully-qualified name `SheafOfModules.pushforward_additive` ambiguous and turn
-- module-mode elaboration of the library's root module into a hard error.

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- The pullback of sheaves of modules along a morphism of ringed sites is additive, being a
left adjoint of an additive functor. -/
public instance pullback_additive : (pullback.{u} φ).Additive :=
  (pullbackPushforwardAdjunction.{u} φ).left_adjoint_additive

end Additive

end SheafOfModules

end
