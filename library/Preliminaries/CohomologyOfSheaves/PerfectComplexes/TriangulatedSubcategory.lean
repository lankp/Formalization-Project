/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/TriangulatedSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.Functor
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective

/-!
# Perfect objects form a triangulated subcategory

## Main results

* `DCAG.Cohomology.PerfectTriangulatedSubcategory.isPerfect_zero`: the zero object of the derived
  category of modules on a ringed space is perfect.
* `DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect`: the perfect objects
  form a triangulated subcategory.

## References

* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
* [Stacks Project, Tag 0FDG](https://stacks.math.columbia.edu/tag/0FDG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect
open scoped ZeroObject

namespace DCAG.Cohomology.PerfectTriangulatedSubcategory

universe u d

variable {X : RingedSpace.{u, u}}

/-- The zero object of the derived category is perfect. -/
theorem isPerfect_zero [HasDerivedCategory.{d} (OXMod.{u, u} X)] :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (0 : DerivedCategory (OXMod.{u, u} X)) := by
  refine ⟨0, ?_, ⟨(DerivedCategory.Q (C := OXMod.{u, u} X)).mapZeroObject⟩⟩
  refine ⟨ULift.{u} Unit, (fun _ ↦ ⊤), by simp, fun _ ↦ ⟨0, ?_, ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · apply Set.Finite.subset (s := (∅ : Set ℤ)) Set.finite_empty
      intro j hj
      exact hj ((HomologicalComplex.eval _ _ j).map_isZero (isZero_zero _))
    · intro j
      exact isDirectSummandOfFiniteFree_of_isZero
        ((HomologicalComplex.eval _ _ j).map_isZero (isZero_zero _))
  · refine ⟨0, ?_⟩
    let F := (AlgebraicGeometry.RingedSpace.restrictModules.{u} X
      ⊤).mapHomologicalComplex (ComplexShape.up ℤ)
    have : IsIso (0 : (0 : CochainComplex
        (OXMod.{u, u} (X.restrict (⊤ : Opens X.carrier).isOpenEmbedding)) ℤ) ⟶
        F.obj (0 : CochainComplex (OXMod.{u, u} X) ℤ)) :=
      (isIsoZero_iff_source_target_isZero _ _).2
        ⟨isZero_zero _, Functor.map_isZero _ (isZero_zero _)⟩
    infer_instance

/-- The perfect objects form a triangulated subcategory of the derived category. See also
[SGA 6, Expose I, 5.8.4]. -/
instance isTriangulated_isPerfect (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] :
    ObjectProperty.IsTriangulated
      (DCAG.Cohomology.PerfectComplexes.IsPerfect : ObjectProperty (DerivedCategory
        (OXMod.{u, u} X))) where
  toContainsZero := ⟨⟨0, isZero_zero _, isPerfect_zero⟩⟩
  toIsStableUnderShift := ⟨fun n ↦ ⟨fun _ hK ↦
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift hK n⟩⟩
  toIsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦
      DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished T hT h₁ h₃)

end DCAG.Cohomology.PerfectTriangulatedSubcategory

end
