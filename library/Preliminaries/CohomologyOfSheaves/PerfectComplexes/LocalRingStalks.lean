/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LocalRingStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.SheavesOfModules.Sheaves.RecoveryExtend.FiniteLocallyFreeRetract

/-!
# Perfect objects on a locally ringed space

Over a local ring a direct summand of a finite free module is free. So on a ringed space whose
stalks are local rings the terms of a strictly perfect complex are finite locally free.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfect_iff_hasFiniteLocallyFreeRepresentation`: on such a space
  an object of the derived category is perfect if and only if it has a finite locally free
  representation.

## References

* [Stacks Project, Tag 0BCJ](https://stacks.math.columbia.edu/tag/0BCJ)
* [Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- Let `X` be a ringed space whose stalks are local rings. An object of the derived category is
perfect if and only if a complex that represents it receives, on the members of an open cover,
quasi-isomorphisms from bounded complexes with finite locally free terms. See [Stacks, Tag 0BCJ]. -/
@[stacks 0BCJ "(1) is equivalent to (2)"]
theorem isPerfect_iff_hasFiniteLocallyFreeRepresentation
    [∀ x : X.carrier, IsLocalRing (ToType (X.presheaf.stalk x))]
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] (K : DerivedCategory (OXMod.{u, u} X)) :
    IsPerfect K ↔ HasFiniteLocallyFreeRepresentation K := by
  refine ⟨fun hK ↦ ?_, fun hrep ↦ isPerfect_of_hasFiniteFreeRepresentation
    ((hasFiniteLocallyFreeRepresentation_iff_hasFiniteFreeRepresentation K).mp hrep)⟩
  obtain ⟨E, hE, hEK⟩ := hK
  obtain ⟨I, U, hU, hmodels⟩ := (isPerfectComplex_iff E).mp hE
  refine ⟨E, hEK, I, U, hU, fun i ↦ ?_⟩
  obtain ⟨P, hstrict, f, hf⟩ := hmodels i
  refine ⟨P, hstrict.bounded, fun j ↦ ?_, f, hf⟩
  obtain ⟨n, hret⟩ :=
    (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract (P.X j)).mp
      (hstrict.directSummand j)
  let Y := X.restrict (U i).isOpenEmbedding
  let _ : ∀ y : Y.carrier, IsLocalRing (ToType (Y.sheaf.presheaf.stalk y)) := fun y ↦
    RingEquiv.isLocalRing
      ((X.restrictStalkIso (U i).isOpenEmbedding y).symm.commRingCatIsoToRingEquiv)
  exact DCAG.SheafOfModules.isFiniteLocallyFree_of_retract
    (X := Y.carrier) (O := Y.sheaf) hret (isFiniteLocallyFree_finiteFree Y n)

end AlgebraicGeometry.RingedSpace

end
