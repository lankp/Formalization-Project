/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes

/-!
# Functors and strictly perfect complexes

Let `R` and `S` be sheaves of rings on two sites, and let `F` be a right exact functor from the
`R`-modules to the `S`-modules that sends `R` to `S`. Then `F` sends direct summands of finite free
modules to such modules, and strictly perfect complexes to strictly perfect complexes. A shift of a
strictly perfect complex is strictly perfect.

## Main results

* `SheafOfModules.isDirectSummandOfFiniteFree_map`, `SheafOfModules.isStrictlyPerfect_map`
* `SheafOfModules.isStrictlyPerfect_shift`

## References

* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w

namespace SheafOfModules

section Transport

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A right exact functor that sends the unit to the unit sends direct summands of finite free
modules to direct summands of finite free modules. -/
theorem isDirectSummandOfFiniteFree_map
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S) [PreservesFiniteColimits F]
    (e : F.obj (unit R) ≅ unit S) (M : SheafOfModules.{w} R)
    (hM : IsDirectSummandOfFiniteFree R M) :
    IsDirectSummandOfFiniteFree S (F.obj M) := by
  obtain ⟨n, j, r, hjr⟩ := (isDirectSummandOfFiniteFree_iff_free R M).mp hM
  let eF := mapFreeIso F (ULift.{w} (Fin n)) e.symm
  refine (isDirectSummandOfFiniteFree_iff_free S _).mpr
    ⟨n, F.map j ≫ eF.inv, eF.hom ≫ F.map r, ?_⟩
  rw [Category.assoc, ← Category.assoc eF.inv, eF.inv_hom_id, Category.id_comp,
    ← Functor.map_comp, hjr, CategoryTheory.Functor.map_id]

/-- A right exact functor that sends the unit to the unit sends strictly perfect complexes to
strictly perfect complexes. -/
theorem isStrictlyPerfect_map
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S) [F.Additive] [PreservesFiniteColimits F]
    (e : F.obj (unit R) ≅ unit S) {P : CochainComplex (SheafOfModules.{w} R) ℤ}
    (hP : IsStrictlyPerfect R P) :
    IsStrictlyPerfect S ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  bounded := hP.bounded.subset fun _ hi hz ↦ hi (Functor.map_isZero F hz)
  termDirectSummand i := isDirectSummandOfFiniteFree_map F e (P.X i) (hP.termDirectSummand i)

end Transport

section Shift

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A shift of a strictly perfect complex is strictly perfect. -/
theorem isStrictlyPerfect_shift {P : CochainComplex (SheafOfModules.{w} R) ℤ}
    (hP : IsStrictlyPerfect R P) (n : ℤ) : IsStrictlyPerfect R (P⟦n⟧) where
  bounded := by
    simpa only [CochainComplex.shiftFunctor_obj_X', Set.preimage_ofPred_eq] using
      hP.bounded.preimage (add_left_injective n).injOn
  termDirectSummand i := by
    simpa only [CochainComplex.shiftFunctor_obj_X'] using hP.termDirectSummand (i + n)

end Shift

end SheafOfModules

end
