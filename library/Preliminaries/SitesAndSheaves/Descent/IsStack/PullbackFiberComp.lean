/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/IsStack/PullbackFiberComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.IsStack.FiberIso
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiber

/-!
# The pullback along an identity in a fibre category

## Main definitions

* `CategoryTheory.Functor.pullbackFiberIdIso`: the pullback of an object along an identity is the
  object.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe v₁ v₂ u₁ u₂

namespace Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

variable {p : 𝒳 ⥤ 𝒮} [p.IsFibered] {W : 𝒮} {y y' : p.Fiber W} {Z : 𝒮}

/-- The chosen pullback of an object along an identity is isomorphic to the object in the fibre. -/
noncomputable def pullbackFiberIdIso {T : 𝒮} (y : p.Fiber T) :
    pullbackFiber p y (𝟙 T) ≅ y :=
  have : p.IsHomLift (𝟙 T) (𝟙 y.1) := IsHomLift.id y.2
  fiberIsoOfCartesian (𝟙 T) (IsPreFibered.pullbackMap y.2 (𝟙 T)) (𝟙 y.1)
    (IsPreFibered.pullbackMap.IsCartesian _ _) inferInstance

/-- The isomorphism `pullbackFiberIdIso` is the chosen cartesian lift of the identity. -/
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
