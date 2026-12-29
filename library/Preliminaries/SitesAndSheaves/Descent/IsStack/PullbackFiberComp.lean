/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/IsStack/PullbackFiberComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.IsStack.FiberIso

/-!
# The chosen pullback of a chosen pullback

The chosen pullback of `f^* y` along `ε` is a cartesian lift of `ε ≫ f` at `y`, hence canonically
isomorphic to the chosen pullback along the composite. The comparison is taken along a *named*
morphism equal to `ε ≫ f` (`CategoryTheory.Functor.pullbackFiberCompIso'`) so that its target can
be the chosen pullback along a morphism given by other means, with
`CategoryTheory.Functor.pullbackFiberCompIso` the case of the composite itself.

## Main definitions

* `CategoryTheory.Functor.pullbackFiberIdIso`, the chosen pullback along an identity;
-/

@[expose] public section

-- Needed throughout: the transfer lemmas below relate `p` and `P.ι ⋙ p`, and the instance
-- arguments of `IsHomLift` and `IsCartesian` are only found after unfolding the composite.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory

open Limits Opposite

universe v₁ v₂ u₁ u₂

namespace Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

variable {p : 𝒳 ⥤ 𝒮} [p.IsFibered] {W : 𝒮} {y y' : p.Fiber W} {Z : 𝒮}

/-- The chosen pullback along an identity is canonically isomorphic, in the fibre, to the object
itself. -/
noncomputable def pullbackFiberIdIso {T : 𝒮} (y : p.Fiber T) :
    pullbackFiber p y (𝟙 T) ≅ y :=
  have : p.IsHomLift (𝟙 T) (𝟙 y.1) := IsHomLift.id y.2
  fiberIsoOfCartesian (𝟙 T) (IsPreFibered.pullbackMap y.2 (𝟙 T)) (𝟙 y.1)
    (IsPreFibered.pullbackMap.IsCartesian _ _) inferInstance

/-- The forward direction of `pullbackFiberIdIso`, seen in `𝒳`, is the chosen cartesian lift of
the identity. -/
@[simp]
lemma pullbackFiberIdIso_hom_fac {T : 𝒮} (y : p.Fiber T) :
    Fiber.fiberInclusion.map (pullbackFiberIdIso y).hom = IsPreFibered.pullbackMap y.2 (𝟙 T) := by
  have hid : p.IsHomLift (𝟙 T) (𝟙 y.1) := IsHomLift.id y.2
  have := hid
  exact (Category.comp_id _).symm.trans (fiberIsoOfCartesian_hom_fac (p := p) (b := 𝟙 T)
    (z := pullbackFiber p y (𝟙 T)) (z' := y) (a := y.1)
    (IsPreFibered.pullbackMap y.2 (𝟙 T)) (𝟙 y.1)
    (IsPreFibered.pullbackMap.IsCartesian y.2 (𝟙 T)) inferInstance)

end Functor

end CategoryTheory
