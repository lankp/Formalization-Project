/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/SheafifyOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Geometry.RingedSpace.Basic

/-!
# Sheafification of abelian presheaves on a ringed space

The presheaves of abelian groups on a ringed space have a sheafification, and a morphism of
presheaves is an isomorphism after sheafification if and only if it is locally bijective.

## Implementation notes

The instances are scoped, since they hold for all essentially small sites and would slow down the
search elsewhere.
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.Topology.RingedSpaceSheafifyOpens

/-- The presheaves of abelian groups on a ringed space have a sheafification. -/
scoped instance opensHasSheafifyAddCommGrpCat {X : RingedSpace.{u, u}} :
    HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _

/-- A morphism of presheaves of abelian groups on a ringed space is an isomorphism after
sheafification if and only if it is locally bijective. -/
scoped instance opensWEqualsLocallyBijectiveAddCommGrpCat {X : RingedSpace.{u, u}} :
    (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _

end DCAG.Topology.RingedSpaceSheafifyOpens
