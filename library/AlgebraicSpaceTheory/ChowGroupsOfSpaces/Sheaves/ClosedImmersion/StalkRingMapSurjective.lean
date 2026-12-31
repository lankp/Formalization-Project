/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/StalkLength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact

/-!
# Surjectivity of the map of stalks with values in rings

A morphism of ringed spaces has a map on stalks with values in commutative rings and one with values
in rings.

## Main results

* `DCAG.ClosedImmersion.surjective_stalkRingMap_of_surjective_stalkMap`: the second is surjective if
  the first is.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.ClosedImmersion

/-- The map on stalks of a morphism of ringed spaces, with values in rings, is surjective if the one
with values in commutative rings is. -/
theorem surjective_stalkRingMap_of_surjective_stalkMap {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    (z : Z.carrier)
    (h : Function.Surjective (PresheafedSpace.Hom.stalkMap i.hom z).hom) :
    Function.Surjective (DCAG.RingedSpace.stalkRingMap i z).hom := by
  have hZ := ConcreteCategory.bijective_of_isIso (DCAG.RingedSpace.ringStalkCommIso Z z).hom
  have hX := (ConcreteCategory.bijective_of_isIso (DCAG.RingedSpace.ringStalkCommIso X
    (ConcreteCategory.hom i.hom.base z)).hom).2
  intro b
  obtain ⟨a', ha'⟩ := h ((DCAG.RingedSpace.ringStalkCommIso Z z).hom.hom b)
  obtain ⟨a, ha⟩ := hX a'
  refine ⟨a, hZ.1 ?_⟩
  have key := ConcreteCategory.congr_hom
    (DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso i z) a
  simp only [RingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at key
  rw [key, ha]
  exact ha'

end DCAG.ClosedImmersion

end
