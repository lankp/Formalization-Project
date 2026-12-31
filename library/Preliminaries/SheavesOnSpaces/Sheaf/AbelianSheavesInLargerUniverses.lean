/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SpectralSpaceLimit/CohomologyOnACofilteredLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.Abelian

/-!
# Abelian sheaves in a larger universe

## Main results

* `TopCat.hasSheafify_addCommGrpCat_max`: presheaves of abelian groups on a space have an associated
  sheaf if the groups are in a universe above that of the space.
* `TopCat.Sheaf.pushforward_addCommGrpCat_additive`: the direct image of abelian sheaves is an
  additive functor. -/

public section

open CategoryTheory TopologicalSpace

universe u w

namespace TopCat

/-- Presheaves of abelian groups in a universe above that of the space have an associated sheaf. -/
instance hasSheafify_addCommGrpCat_max (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w} :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, max u w} _ _

/-- The direct image of abelian sheaves along a continuous map is an additive functor. -/
instance Sheaf.pushforward_addCommGrpCat_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{max u w} f).Additive := ⟨rfl⟩

end TopCat

end
