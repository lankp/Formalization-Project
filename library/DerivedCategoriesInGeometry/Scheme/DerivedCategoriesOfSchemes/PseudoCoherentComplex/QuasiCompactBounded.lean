/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/QuasiCompactBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing

/-!
# A perfect object on a quasi-compact scheme is bounded

On a quasi-compact scheme, a perfect object of `D(𝒪_X)` is in `D^b(𝒪_X)`.

## Main results

* `DCAG.AlgebraicGeometry.PerfectCohomology.exists_isGE_isLE_of_isPerfect`
* `DCAG.AlgebraicGeometry.PerfectCohomology.exists_isLE_of_isPerfect`

## References

* [Stacks Project, Tag 0FEP](https://stacks.math.columbia.edu/tag/0FEP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SheafOfModules

universe u d

namespace DCAG.AlgebraicGeometry.PerfectCohomology

/-- A perfect object on a quasi-compact scheme is bounded. -/
theorem exists_isGE_isLE_of_isPerfect (X : Scheme.{u}) [CompactSpace X]
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    ∃ a b : ℤ, K.IsGE a ∧ K.IsLE b := by
  classical
  let C := StrictlyPerfect.OXMod.{u, u} X.toRingedSpace
  let H : ℤ → C := fun n ↦ (DerivedCategory.homologyFunctor C n).obj K
  let S : Set ℤ := {n | ∃ x : X, x ∈ SheafOfModules.supp (H n)}
  have hlocal (x : X) : ∃ U : X.Opens, x ∈ U ∧
      {n : ℤ | ∃ y : X, y ∈ U ∧ y ∈ SheafOfModules.supp (H n)}.Finite := by
    simpa [H, C] using locally_finite_homology X K hK x
  let U : X → X.Opens := fun x ↦ (hlocal x).choose
  obtain ⟨t : Finset (X : Type u), ht⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (X : Type u))).elim_finite_subcover
    (ι := (X : Type u)) (fun x : (X : Type u) ↦ (U x : Set (X : Type u)))
    (fun x ↦ (U x).isOpen) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, (hlocal x).choose_spec.1⟩
  have hUnion : (⋃ x ∈ (t : Set X),
      {n : ℤ | ∃ y : X, y ∈ U x ∧ y ∈ SheafOfModules.supp (H n)}).Finite :=
    t.finite_toSet.biUnion fun x _ ↦ (hlocal x).choose_spec.2
  have hS : S.Finite := hUnion.subset (by
    rintro n ⟨x, hx⟩
    obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨i, hit, x, hxi, hx⟩)
  have hzero (n : ℤ) (hn : n ∉ S) : IsZero (H n) :=
    SheafOfModules.isZero_of_supp_eq_empty _
      (Set.eq_empty_of_forall_notMem fun x hx ↦ hn ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := hS.bddBelow
  obtain ⟨b, hb⟩ := hS.bddAbove
  exact ⟨a, b,
    (DerivedCategory.isGE_iff K a).2 fun n hna ↦ hzero n fun hn ↦ not_le_of_gt hna (ha hn),
    (DerivedCategory.isLE_iff K b).2 fun n hbn ↦ hzero n fun hn ↦ not_le_of_gt hbn (hb hn)⟩

/-- A perfect object on a quasi-compact scheme is bounded above. -/
theorem exists_isLE_of_isPerfect (X : Scheme.{u}) [CompactSpace X]
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    ∃ b : ℤ, K.IsLE b :=
  let ⟨_, b, _, hb⟩ := exists_isGE_isLE_of_isPerfect X K hK
  ⟨b, hb⟩

end DCAG.AlgebraicGeometry.PerfectCohomology

end
