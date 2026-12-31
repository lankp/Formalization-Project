/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LocalPerfectness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RepresentativeIndependence

/-!
# Perfectness is local

## Main results

* `DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_forall_isPerfectComplex_restrict`: a complex
  with perfect restrictions to the members of an open cover represents a perfect object of `D(O_X)`.
* `DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect`: an object of `D(O_X)` with
  perfect restriction to a neighbourhood of every point is perfect.

## References

* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
* [Stacks Project, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace DCAG.Cohomology.PerfectComplexTriangles

universe u d d'

variable {X : RingedSpace.{u, u}}

/-- A complex of `𝒪_X`-modules with a perfect restriction to a neighbourhood of every point
represents a perfect object of `D(𝒪_X)`. -/
theorem isPerfect_of_forall_isPerfectComplex_restrict [HasDerivedCategory.{d} (OXMod.{u} X)]
    (E : CochainComplex (OXMod.{u} X) ℤ)
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfectComplex (X := X.restrict U.isOpenEmbedding)
        (RingedSpace.restrictComplex E U)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (DerivedCategory.Q.obj E) :=
  ⟨E, AlgebraicGeometry.RingedSpace.isPerfectComplex_of_forall_isPerfectComplex_restrict h,
    ⟨Iso.refl _⟩⟩

/-- An object of `D(𝒪_X)` with a perfect restriction to a neighbourhood of every point is
perfect. -/
theorem isPerfect_of_local_isPerfect [HasDerivedCategory.{d} (OXMod.{u} X)]
    [∀ U : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (K : DerivedCategory (OXMod.{u} X))
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfect
        ((RingedSpace.restrictModules.{u, u, u} X U).mapDerivedCategory.obj K)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect K := by
  refine isPerfect_of_iso (DerivedCategory.Q.objObjPreimageIso K)
    (isPerfect_of_forall_isPerfectComplex_restrict _ fun x ↦ ?_)
  obtain ⟨U, hxU, hU⟩ := h x
  exact ⟨U, hxU, AlgebraicGeometry.RingedSpace.isPerfectComplex_of_isPerfect_representation hU
    ⟨((RingedSpace.restrictModules.{u, u, u} X U).mapDerivedCategoryFactors.app _).symm ≪≫
      (RingedSpace.restrictModules.{u, u, u} X U).mapDerivedCategory.mapIso
        (DerivedCategory.Q.objObjPreimageIso K)⟩⟩

end DCAG.Cohomology.PerfectComplexTriangles

end
