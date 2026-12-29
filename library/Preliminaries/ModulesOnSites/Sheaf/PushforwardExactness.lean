/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# Exactness of the direct image of sheaves of modules along a continuous functor

Let `u : C ⥤ D` be a continuous functor of sites and `R` a sheaf of rings on `D`. Restriction
along `u`, that is, the direct image `Mod(R) ⥤ Mod(u_* R)` of Mathlib's
`SheafOfModules.pushforward` for the identity of `u_* R`, is precomposition with `u.op` on
underlying presheaves of modules. It preserves finite limits, and when `u` is moreover
cocontinuous it preserves epimorphisms and finite colimits, so it is an exact functor on sheaves
of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ w

namespace DCAG.SheafOfModules

section Epi

variable {C : Type u₁} [Category.{v₁} C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}} [u.IsContinuous J K]
  (φ : S ⟶ (u.sheafPushforwardContinuous RingCat.{w} J K).obj R)

/-- The direct image of sheaves of modules along a continuous functor is additive. -/
instance pushforward_additive : (_root_.SheafOfModules.pushforward.{w} φ).Additive where
  map_add := by intros; rfl

end Epi

end DCAG.SheafOfModules

end
