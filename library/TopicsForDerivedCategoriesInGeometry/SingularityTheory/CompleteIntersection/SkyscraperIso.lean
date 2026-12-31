/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperEndomorphisms

/-!
# Isomorphisms between shifts of skyscraper sheaves

A shift of the skyscraper sheaf of a closed point determines the point and the shift.

## Main results

* `DCAG.CompleteIntersection.derivedSupp_skyscraperObj`: the support is the point.
* `DCAG.CompleteIntersection.eq_of_skyscraperObj_shift_iso_shift`: the point is determined.
* `DCAG.CompleteIntersection.eq_zero_of_skyscraperObj_iso_shift`: the shift is determined.

## Tags

skyscraper sheaf
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}}

/-- The support of the skyscraper sheaf of a closed point is the point. -/
theorem derivedSupp_skyscraperObj {x : X} (hx : IsClosed ({x} : Set X)) :
    derivedSupp (skyscraperObj X x) = {x} := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  refine ((derivedSupp_eq_of_iso (skyscraperObjIsoSingle x hx)).trans
    (derivedSupp_singleFunctor_obj _)).trans
      ((DCAG.Chow.supp_pushforwardStructureSheaf (X.fromSpecResidueField x)).trans ?_)
  exact Scheme.range_fromSpecResidueField x

/-- Closed points whose skyscraper sheaves have isomorphic shifts are equal. -/
theorem eq_of_skyscraperObj_shift_iso_shift {x y : X} (hx : IsClosed ({x} : Set X))
    (hy : IsClosed ({y} : Set X)) {m n : ℤ}
    (e : (skyscraperObj X x)⟦m⟧ ≅ (skyscraperObj X y)⟦n⟧) : x = y := by
  have h := derivedSupp_eq_of_iso e
  rwa [derivedSupp_shift, derivedSupp_shift, derivedSupp_skyscraperObj hx,
    derivedSupp_skyscraperObj hy, Set.singleton_eq_singleton_iff] at h

/-- Closed points whose skyscraper sheaves are isomorphic are equal. -/
theorem eq_of_skyscraperObj_iso {x y : X} (hx : IsClosed ({x} : Set X))
    (hy : IsClosed ({y} : Set X)) (e : skyscraperObj X x ≅ skyscraperObj X y) : x = y :=
  eq_of_skyscraperObj_shift_iso_shift hx hy ((shiftFunctor _ (0 : ℤ)).mapIso e)

/-- The skyscraper sheaf of a closed point is isomorphic to a shift of such a sheaf only if the
shift is by zero. -/
theorem eq_zero_of_skyscraperObj_iso_shift {x y : X} (hx : IsClosed ({x} : Set X))
    (hy : IsClosed ({y} : Set X)) {n : ℤ} (e : skyscraperObj X x ≅ (skyscraperObj X y)⟦n⟧) :
    n = 0 := by
  by_contra hn
  refine not_isZero_skyscraperObj hy
    ((DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun j ↦ ?_)
  obtain rfl | hj := eq_or_ne j 0
  · exact (isZero_homology_skyscraperObj x hx (-n) (neg_ne_zero.2 hn)).of_iso
      (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso n (-n) 0 (by lia)).symm.app _ ≪≫
        (DerivedCategory.homologyFunctor X.Modules (-n)).mapIso e.symm)
  · exact isZero_homology_skyscraperObj y hy j hj

end DCAG.CompleteIntersection
