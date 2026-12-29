/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/OfPreservesFiniteLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Sites.Point.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Points of a site with finite limits

Let `C` be a site in which finite limits exist. Then a point of `C` is given by a functor
`u : C ⥤ Set` such that

1. `u` commutes with finite limits, and
2. if `{U_i → U}` is a covering, then `∐ u(U_i) → u(U)` is surjective.

A point of a site in Mathlib's sense, `CategoryTheory.GrothendieckTopology.Point`, is a functor
whose category of elements is cofiltered and initially small and which satisfies clause (2) for
covering sieves. When `C` has finite limits the two descriptions agree, with the same underlying
functor `u`.
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Joint surjectivity of `u` on covering sieves: every section of `u` over `U` is, locally on a
covering sieve of `U`, in the image of `u`. -/
def Functor.CoveringJointlySurjective (u : C ⥤ Type w) (J : GrothendieckTopology C) : Prop :=
  ∀ ⦃U : C⦄ (R : Sieve U), R ∈ J U → ∀ x : u.obj U,
    ∃ (Y : C) (f : Y ⟶ U) (_ : R f) (y : u.obj Y), u.map f y = x

end CategoryTheory
