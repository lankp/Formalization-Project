/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionCommShift
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Basic
import Preliminaries.DerivedCategories.LeftDerivedShift
import Preliminaries.HomologicalAlgebra.RightExactHomologyComparison.Shift

/-!
# The cohomology sheaves of a derived pullback and shifts

## Main results

* `DCAG.Duality.cohomologyPullbackMap_shift`: the canonical map $f^*H^m(M) \to
  H^m(\mathbf{L}f^*M)$ is compatible with shifts.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The derived pullback of schemes commutes with shifts, as a left derived functor. -/
@[expose, instance_reducible]
noncomputable def commShiftDerivedPullback : (derivedPullback f).CommShift ℤ :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackLeftDerivedCommShift
    f.toLRSHom.toShHom

attribute [local instance] commShiftDerivedPullback

/-- The map from the derived pullback to the pullback on the homotopy category is compatible with
shifts. -/
theorem commShift_derivedPullbackComparison :
    letI := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackLeftDerivedCommShift
      f.toLRSHom.toShHom
    NatTrans.CommShift
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        f.toLRSHom.toShHom) ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift_compatibility _ _
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y.toSheafedSpace))
      (ComplexShape.up ℤ)) ℤ

/-- The map $\mathbf{L}f^*P \to f^*P$ is compatible with shifts. -/
theorem derivedPullbackCounit_commShift : NatTrans.CommShift (derivedPullbackCounit f) ℤ :=
  letI : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      f.toLRSHom.toShHom).CommShift ℤ := commShiftDerivedPullback f
  Functor.commShift_leftDerivedCounit (Scheme.Modules.pullback f) (derivedPullback f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        f.toLRSHom.toShHom) (commShift_derivedPullbackComparison f)

/-- The canonical map $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$ is compatible with the isomorphisms
$H^a(M[n]) \cong H^{n + a}(M)$. -/
theorem cohomologyPullbackMap_shift (M : DerivedCategory Y.Modules) {n a a' : ℤ} (h : n + a = a') :
    (Scheme.Modules.pullback f).map (((DerivedCategory.homologyFunctor Y.Modules 0).shiftIso
        n a a' h).hom.app M) ≫ (cohomologyPullbackMap f a').app M =
      (cohomologyPullbackMap f a).app (M⟦n⟧) ≫
        (DerivedCategory.homologyFunctor X.Modules a).map
          (((derivedPullback f).commShiftIso n).hom.app M) ≫
          ((DerivedCategory.homologyFunctor X.Modules 0).shiftIso n a a' h).hom.app _ := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_kFlat_iso M
  have hi := isIso_derivedPullbackCounit_app f hP
  have key := Functor.map_shiftIso_comp_of_factors (derivedPullbackCounit_commShift f)
    (cohomologyPullbackMap_app_Q f) P h (Functor.homologyComparison_shift _ P h)
  let F (Z : Scheme.{u}) := DerivedCategory.homologyFunctor Z.Modules
  let τ : (shiftFunctor _ n ⋙ F Y a) ⋙ Scheme.Modules.pullback f ⟶ derivedPullback f ⋙ F X a' :=
    Functor.whiskerRight ((F Y 0).shiftIso n a a' h).hom (Scheme.Modules.pullback f) ≫
      cohomologyPullbackMap f a'
  let τ' : (shiftFunctor _ n ⋙ F Y a) ⋙ Scheme.Modules.pullback f ⟶ derivedPullback f ⋙ F X a' :=
    Functor.whiskerLeft (shiftFunctor _ n) (cohomologyPullbackMap f a) ≫
      Functor.whiskerRight ((derivedPullback f).commShiftIso n).hom (F X a) ≫
        Functor.whiskerLeft (derivedPullback f) ((F X 0).shiftIso n a a' h).hom
  have h1 := τ.naturality e.inv
  rw [show τ.app (DerivedCategory.Q.obj P) = τ'.app (DerivedCategory.Q.obj P) from key,
    τ'.naturality e.inv] at h1
  exact ((cancel_mono _).1 h1).symm

end DCAG.Duality
