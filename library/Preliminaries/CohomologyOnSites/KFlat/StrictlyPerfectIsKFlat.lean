/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/StrictlyPerfectIsKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes

/-!
# Strictly perfect complexes on a ringed site are K-flat

## Main results

* `AlgebraicGeometry.RingedSite.isStrictlyLE_of_isStrictlyPerfect`: a strictly perfect complex is
  bounded above.
* `AlgebraicGeometry.RingedSite.kFlat_of_isStrictlyPerfect`: a strictly perfect complex is K-flat.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A strictly perfect complex is bounded above. -/
theorem isStrictlyLE_of_isStrictlyPerfect
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hK : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf X.O) K) :
    ∃ n : ℤ, K.IsStrictlyLE n := by
  obtain ⟨n, hn⟩ := hK.bounded.bddAbove
  refine ⟨n, (CochainComplex.isStrictlyLE_iff K n).2 fun i hi ↦ ?_⟩
  by_contra h
  exact hi.not_ge (hn h)

/-- A strictly perfect complex on a ringed site is K-flat. -/
theorem kFlat_of_isStrictlyPerfect
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hK : IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf X.O) K) :
    DCAG.SheafOfModules.IsKFlat X.O K :=
  DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat X.O K (isStrictlyLE_of_isStrictlyPerfect X K hK)
    fun i ↦ DCAG.SheafOfModules.isFlat_X_of_isStrictlyPerfect (Y := X) hK i

end AlgebraicGeometry.RingedSite

end
