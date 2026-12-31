/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Locality/CohomologyVanishesLocally.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits

/-!
# The underlying abelian sheaf of a finite colimit of sheaves of modules

## Main results

* `SheafOfModules.preservesFiniteColimits_toSheaf`: the functor from sheaves of modules to abelian
  sheaves preserves finite colimits. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w

/-- The functor from sheaves of modules on a site to abelian sheaves preserves finite colimits. -/
instance SheafOfModules.preservesFiniteColimits_toSheaf {C : Type*} [Category* C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat) [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{w} R) where
  preservesFiniteColimits K _ _ := by
    have h := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)
    have := h.fullyFaithfulROfIsIsoCounit.full
    have := h.fullyFaithfulROfIsIsoCounit.faithful
    exact (h.preservesColimitsOfShape_iff _ K).2 <| preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm

end
