/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Shift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologySheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
import Preliminaries.DerivedCategories.Shift.CommShiftOfComp

/-!
# Cohomology sheaves and shifts on the derived category of quasi-coherent complexes

## Main definitions

* `DCAG.Duality.cohomologyShiftIso`: the isomorphism $H^a(M[n]) \cong H^{n + a}(M)$.

## Main results

* `DCAG.Duality.cohomologyPullbackMap_shiftQCoh`: the canonical map $f^*H^m(M) \to
  H^m(\mathbf{L}f^*M)$ is compatible with these isomorphisms.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

section Diagrams

variable {C : Type*} [Category C]

private theorem comp_eq_of_eq_id {A B D : C} {i : A ⟶ A} {j : D ⟶ D} {x : A ⟶ B}
    {y : B ⟶ D} (hi : i = 𝟙 _) (hj : j = 𝟙 _) : i ≫ (x ≫ y) ≫ j = x ≫ y := by
  rw [hi, hj, Category.id_comp, Category.comp_id]

/-- The diagram of `DCAG.Duality.cohomologyPullbackMap_shiftQCoh`. -/
private theorem comp_eq_of_shift {A B D E F G H I : C} {x : A ⟶ B} {y : B ⟶ D} {t : D ⟶ E}
    {t₁ : A ⟶ F} {c : F ⟶ G} {i : G ⟶ H} {z : H ⟶ E} {t₂ : B ⟶ I} {c' : I ⟶ H} {j : F ⟶ I}
    (h₁ : y ≫ t = t₂ ≫ c' ≫ z) (h₂ : c ≫ i = j ≫ c') (h₃ : x ≫ t₂ = t₁ ≫ j) :
    (x ≫ y) ≫ t = t₁ ≫ c ≫ i ≫ z := by
  rw [Category.assoc, h₁, reassoc_of% h₃, reassoc_of% h₂]

end Diagrams

section Shift

variable {W : Scheme.{u}}

/-- The isomorphism $H^a(M[n]) \cong H^{n + a}(M)$. -/
@[expose]
noncomputable def cohomologyShiftIso (M : quasiCoherentDerivedCategory W) {n a a' : ℤ}
    (e : n + a = a') :
    cohomologySheaf (M⟦n⟧).obj a ≅ cohomologySheaf M.obj a' :=
  (DerivedCategory.homologyFunctor W.Modules a).mapIso
      (((ObjectProperty.ι _).commShiftIso n).app M) ≪≫
    ((DerivedCategory.homologyFunctor W.Modules 0).shiftIso n a a' e).app M.obj

/-- The isomorphism $H^a(M[n]) \cong H^{n + a}(M)$ is natural in `M`. -/
theorem cohomologyShiftIso_hom_naturality {M N : quasiCoherentDerivedCategory W} (φ : M ⟶ N)
    {n a a' : ℤ} (e : n + a = a') :
    (DerivedCategory.homologyFunctor W.Modules a).map (φ⟦n⟧').hom ≫ (cohomologyShiftIso N e).hom =
      (cohomologyShiftIso M e).hom ≫ (DerivedCategory.homologyFunctor W.Modules a').map φ.hom := by
  have h1 := ((ObjectProperty.ι _).commShiftIso n).hom.naturality φ
  have h2 := ((DerivedCategory.homologyFunctor W.Modules 0).shiftIso n a a' e).hom.naturality φ.hom
  have h3 := ((DerivedCategory.homologyFunctor W.Modules a).map_comp _ _).symm.trans
    (((DerivedCategory.homologyFunctor W.Modules a).congr_map h1).trans
      ((DerivedCategory.homologyFunctor W.Modules a).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((h3 =≫ _).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg _ h2).trans (Category.assoc _ _ _).symm)

end Shift

variable {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] (f : X ⟶ Y)

/-- The derived pullback on $D_{qc}$ commutes with shifts, as the left adjoint of the derived direct
image. -/
@[expose, instance_reducible]
noncomputable def commShiftPullbackQCoh : (pullbackQCoh f).CommShift ℤ :=
  commShiftQuasiCoherentDerivedPullback f (isQuasicoherent_homology_derivedPullback' f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

attribute [local instance] commShiftDerivedPullback commShiftPullbackQCoh

/-- The commutation of the derived pullback with shifts on $D_{qc}$ is the one on the whole derived
category, by AxiomMath's `DCAG.Duality.commShift_quasiCoherentDerivedPullback_eq`. -/
theorem commShiftIso_pullbackQCoh (M : quasiCoherentDerivedCategory Y) (n : ℤ) :
    (((pullbackQCoh f).commShiftIso n).hom.app M).hom ≫
      ((ObjectProperty.ι _).commShiftIso n).hom.app ((pullbackQCoh f).obj M) =
    (derivedPullback f).map (((ObjectProperty.ι _).commShiftIso n).hom.app M) ≫
      ((derivedPullback f).commShiftIso n).hom.app M.obj := by
  have h := commShift_quasiCoherentDerivedPullback_eq f
    (isQuasicoherent_homology_derivedPullback' f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
  refine (Functor.CommShift.map_ofComp_hom_app_comp (c := commShiftPullbackQCoh f) _ h M n).trans ?_
  refine (congrArg (fun k ↦ _ ≫ k ≫ _) (Functor.commShiftIso_comp_hom_app _ _ _ _)).trans ?_
  exact comp_eq_of_eq_id rfl (CategoryTheory.Functor.map_id _ _)

/-- The canonical map $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$ is compatible with the isomorphisms
$H^a(M[n]) \cong H^{n + a}(M)$. -/
theorem cohomologyPullbackMap_shiftQCoh (M : quasiCoherentDerivedCategory Y) {n a a' : ℤ}
    (e : n + a = a') :
    (Scheme.Modules.pullback f).map (cohomologyShiftIso M e).hom ≫
        (cohomologyPullbackMap f a').app M.obj =
      (cohomologyPullbackMap f a).app (M⟦n⟧).obj ≫
        (DerivedCategory.homologyFunctor X.Modules a).map
          (((pullbackQCoh f).commShiftIso n).hom.app M).hom ≫
          (cohomologyShiftIso ((pullbackQCoh f).obj M) e).hom := by
  have h1 := cohomologyPullbackMap_shift f M.obj e
  have h2 := commShiftIso_pullbackQCoh f M n
  have h3 := (cohomologyPullbackMap f a).naturality
    (((ObjectProperty.ι _).commShiftIso n).hom.app M)
  let H := DerivedCategory.homologyFunctor X.Modules a
  exact (((Scheme.Modules.pullback f).map_comp _ _) =≫ _).trans (comp_eq_of_shift h1
    ((H.map_comp _ _).symm.trans ((H.congr_map h2).trans (H.map_comp _ _))) h3)

end DCAG.Duality
