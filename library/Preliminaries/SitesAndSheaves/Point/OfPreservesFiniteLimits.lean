/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/OfPreservesFiniteLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Functors that are jointly surjective on coverings

## Main definitions

* `CategoryTheory.Functor.CoveringJointlySurjective`: a functor to sets is jointly surjective on
  the covering sieves of a site.
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A functor `u` to sets is jointly surjective on coverings if for each covering sieve of `U` each
element of `u(U)` is in the image of `u(f)` for an `f` in the sieve. -/
def Functor.CoveringJointlySurjective (u : C ⥤ Type w) (J : GrothendieckTopology C) : Prop :=
  ∀ ⦃U : C⦄ (R : Sieve U), R ∈ J U → ∀ x : u.obj U,
    ∃ (Y : C) (f : Y ⟶ U) (_ : R f) (y : u.obj Y), u.map f y = x

end CategoryTheory
