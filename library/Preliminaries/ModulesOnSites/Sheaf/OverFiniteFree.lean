/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/OverFiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Restriction of sheaves of modules is additive

## Main results

* `SheafOfModules.instAdditivePushforward`: the pushforward of sheaves of modules is additive.
* `SheafOfModules.instAdditiveOverFunctor`: the restriction to a slice is additive.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL) — the definitions of free,
  finite free and finite locally free sheaves of modules on a ringed site.
-/

@[expose] public section

open CategoryTheory Limits

universe t w v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {G : C ⥤ D}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}} [Functor.IsContinuous G J K]

/-- Restriction of sheaves of modules along a continuous functor is additive. -/
instance instAdditivePushforward
    (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{w} J K).obj R) :
    (SheafOfModules.pushforward.{t} φ).Additive where
  map_add := rfl

variable (T : Sheaf J RingCat.{w})

/-- Restriction of sheaves of modules to a slice site is additive. -/
instance instAdditiveOverFunctor (X : C) : (SheafOfModules.overFunctor.{t} T X).Additive where
  map_add := rfl

/-- Restriction of sheaves of modules from the slice site over `Y` to the slice site over `X`
along `h : X ⟶ Y` is additive. -/
instance instAdditiveOverMap {X Y : C} (h : X ⟶ Y) :
    (SheafOfModules.overMap.{t} T h).Additive where
  map_add := rfl

end SheafOfModules

end
