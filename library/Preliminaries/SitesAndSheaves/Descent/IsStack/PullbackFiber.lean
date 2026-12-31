/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/IsStack/PullbackFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# The pullback of an object of a fibre category

## Main definitions

* `CategoryTheory.Functor.pullbackFiber`: the chosen pullback of an object over `U` along
  `f : V ⟶ U`, for a prefibred functor.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe v₁ v₂ u₁ u₂

namespace Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- The chosen pullback along `f : V ⟶ U` of an object `x` of the fibre over `U`, an object of the
fibre over `V`. -/
@[implicit_reducible]
noncomputable def pullbackFiber (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] {V U : 𝒮}
    (x : p.Fiber U) (f : V ⟶ U) : p.Fiber V :=
  ⟨IsPreFibered.pullbackObj x.2 f, IsPreFibered.pullbackObj_proj x.2 f⟩

end Functor

end CategoryTheory
