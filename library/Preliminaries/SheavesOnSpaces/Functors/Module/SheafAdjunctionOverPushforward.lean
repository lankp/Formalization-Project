/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/SheafAdjunctionOverPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pushforward of a sheaf of rings

## Main definitions

* `opensMap`: the functor `V ↦ f⁻¹(V)` on open sets.
* `pushOfRing`: the pushforward `f_*𝒪` of a sheaf of rings.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- The functor `V ↦ f⁻¹(V)` on open sets given by a continuous map. It is an abbreviation, so
that the instances on `Opens.map` apply. -/
@[sga "4 III 1.9.1", sga "4 IV 4.1.1" "the functor f^{-1}"]
abbrev opensMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Functor (Opens Y) (Opens X) :=
  Opens.map f

/-- The pushforward `f_*𝒪` of a sheaf of rings, `(f_*𝒪)(V) = 𝒪(f⁻¹(V))`. -/
noncomputable def pushOfRing {X Y : TopCat.{u}} (f : X ⟶ Y)
    (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    Sheaf (Opens.grothendieckTopology Y) RingCat.{u} :=
  ((opensMap f).sheafPushforwardContinuous RingCat _ _).obj 𝒪
