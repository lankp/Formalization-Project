/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/SelfExtOnACollectionOfOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic

/-!
# The pushforward of the structure sheaf

For a ringed space $X$ and a continuous map $g \colon X \to T$ the space $T$ with the sheaf $g_*
\mathcal O_X$ is a ringed space, and $g$ is a morphism of ringed spaces to it.

## Main definitions

* `RingedSpace.pushforward`: the ringed space $(T, g_* \mathcal O_X)$.
* `RingedSpace.toPushforward`: the morphism $(X, \mathcal O_X) \to (T, g_* \mathcal O_X)$. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace RingedSpace

variable {X : AlgebraicGeometry.RingedSpace.{u, u}} {T : TopCat.{u}} (g : X.carrier ⟶ T)

-- An abbreviation: its underlying space and its structure sheaf are found by unfolding.
/-- The ringed space $(T, g_* \mathcal O_X)$. -/
abbrev pushforward : AlgebraicGeometry.RingedSpace.{u, u} where
  carrier := T
  presheaf := ((TopCat.Sheaf.pushforward CommRingCat.{u} g).obj X.sheaf).1
  IsSheaf := ((TopCat.Sheaf.pushforward CommRingCat.{u} g).obj X.sheaf).2

-- An abbreviation: its underlying continuous map is found by unfolding.
/-- The morphism $(X, \mathcal O_X) \to (T, g_* \mathcal O_X)$. -/
abbrev toPushforward : X ⟶ pushforward g :=
  InducedCategory.homMk { base := g, c := 𝟙 _ }

end RingedSpace

end
