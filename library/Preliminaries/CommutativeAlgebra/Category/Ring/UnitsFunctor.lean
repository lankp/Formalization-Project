/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Torsors/GeneratorsOfARankOneModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The functor of units of commutative rings

## Main definitions

* `CommRingCat.unitsAddCommGrpFunctor`: the functor $R \mapsto R^\times$ with values in additive
  abelian groups.
-/

@[expose] public section

open CategoryTheory

universe u

/-- The functor $R \mapsto R^\times$ from commutative rings to abelian groups, written additively.
It is reducible so that instance search finds that it preserves limits. -/
noncomputable abbrev CommRingCat.unitsAddCommGrpFunctor :
    CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

end
