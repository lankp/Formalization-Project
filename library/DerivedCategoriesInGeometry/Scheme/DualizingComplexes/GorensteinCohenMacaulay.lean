/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/GorensteinCohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# Gorenstein local rings are Cohen--Macaulay

## Main results

* `Dualizing.IsGorensteinLocalRing.isCohenMacaulayLocalRing`: a Gorenstein local ring is
  Cohen--Macaulay.

## References

* [Stacks Project, Tag 0DW8](https://stacks.math.columbia.edu/tag/0DW8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A shift of a module in degree zero has cohomology in one degree only. -/
private theorem isCohomologicallyConcentratedInOneDegree_shift_single
    {A : Type u} [CommRing A] (M : ModuleCat.{u} A) (m : ℤ) :
    IsCohomologicallyConcentratedInOneDegree
      (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)⟦-m⟧) := by
  refine ⟨m, fun i hi ↦ ?_⟩
  have e : (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)⟦-m⟧) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) m).obj M :=
    ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso (-m) m 0 (by lia)).app M
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) m).obj M)) :=
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) m M i hi).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).app
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) m).obj M))
  exact hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e)

/-- A Gorenstein local ring is Cohen--Macaulay. -/
theorem IsGorensteinLocalRing.isCohenMacaulayLocalRing (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (hA : IsGorensteinLocalRing A) :
    IsCohenMacaulayLocalRing A := by
  obtain ⟨m, hm⟩ := exists_isNormalizedDualizingComplex_shift.{u, 0}
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) hA
  exact ((isCohenMacaulay_tfae_dualizingComplex _ hm).out 2 1).mp
    (isCohomologicallyConcentratedInOneDegree_shift_single (ModuleCat.of A A) m)

end Dualizing
