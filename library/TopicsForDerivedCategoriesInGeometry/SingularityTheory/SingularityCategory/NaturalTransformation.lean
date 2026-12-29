/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Basic

/-!
# Natural transformations and singularity categories

Let `F` be an exact endofunctor of `D(𝒪_Y)` that preserves `D^b_coh(Y)` and `Perf(Y)`.  A natural
transformation `h : 1 ⟶ F[1]` on `D^b_coh(Y)` whose cones are perfect induces an isomorphism
`F^sg ≅ [-1]` on the singularity category `D_sg(Y)`.

## Main results

* `DCAG.SingularityCategory.nonempty_dsgMap_iso_shiftFunctor`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Section 7.

## Tags

singularity category, Verdier quotient, natural transformation, shift
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}
  (F : D B S hS Y ⥤ D B S hS Y) [F.CommShift ℤ] [F.IsTriangulated]
  (hb : DbCoh Y ≤ (DbCoh Y).inverseImage F) (hp : Perf Y ≤ (Perf Y).inverseImage F)

/-- Let `F` be an exact endofunctor of `D(𝒪_Y)` that preserves `D^b_coh(Y)` and `Perf(Y)`, and let
`h : 1 ⟶ F[1]` be a natural transformation on `D^b_coh(Y)` such that the cone of `h_A` is perfect
for every `A ∈ D^b_coh(Y)`.  Then the functor induced by `F` on `D_sg(Y)` is isomorphic to `[-1]`.
The naturality on `D_sg(Y)` is Mathlib's `CategoryTheory.Localization.liftNatIso`. -/
theorem nonempty_dsgMap_iso_shiftFunctor
    (h : (DbCoh Y).ι ⟶ (DbCoh Y).ι ⋙ F ⋙ shiftFunctor (D B S hS Y) (1 : ℤ))
    (hh : ∀ A : (DbCoh Y).FullSubcategory, (Perf Y).trW (h.app A)) :
    Nonempty (dsgMap F hb hp ≅ shiftFunctor (Dsg Y) (-1 : ℤ)) := by
  let τ : 𝟭 (DbCoh Y).FullSubcategory ⋙ (DbCoh Y).ι ⟶
      (dbCohMap F hb ⋙ shiftFunctor _ (1 : ℤ)) ⋙ (DbCoh Y).ι :=
    h ≫ Functor.whiskerLeft (dbCohMap F hb) ((DbCoh Y).ι.commShiftIso (1 : ℤ)).inv
  let h' : 𝟭 (DbCoh Y).FullSubcategory ⟶ dbCohMap F hb ⋙ shiftFunctor _ (1 : ℤ) :=
    ((DbCoh Y).fullyFaithfulι.whiskeringRight _).preimage τ
  have h'_hom (A : (DbCoh Y).FullSubcategory) : (h'.app A).hom =
      h.app A ≫ ((DbCoh Y).ι.commShiftIso (1 : ℤ)).inv.app ((dbCohMap F hb).obj A) :=
    NatTrans.congr_app (((DbCoh Y).fullyFaithfulι.whiskeringRight _).map_preimage τ) A
  have hiso (A : (DbCoh Y).FullSubcategory) :
      IsIso ((Functor.whiskerRight h' (toDsg Y)).app A) := by
    refine Localization.inverts (toDsg Y) (perfDbCoh Y).trW _ ((trW_perfDbCoh_iff _).2 ?_)
    rw [h'_hom]
    exact ((Perf Y).trW.cancel_right_of_respectsIso _ _).2 (hh A)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight h' (toDsg Y))
  let e : 𝟭 (Dsg Y) ≅ dsgMap F hb hp ⋙ shiftFunctor (Dsg Y) (1 : ℤ) :=
    Localization.liftNatIso (toDsg Y) (perfDbCoh Y).trW (𝟭 _ ⋙ toDsg Y)
      ((dbCohMap F hb ⋙ shiftFunctor _ (1 : ℤ)) ⋙ toDsg Y) _ _
      (h₁ := ⟨Iso.refl _⟩)
      (h₂ := ⟨Functor.isoWhiskerRight (toDsgCompDsgMapIso F hb hp) (shiftFunctor (Dsg Y) (1 : ℤ)) ≪≫
        Functor.isoWhiskerLeft (dbCohMap F hb) ((toDsg Y).commShiftIso (1 : ℤ)).symm⟩)
      (asIso (Functor.whiskerRight h' (toDsg Y)))
  exact ⟨Functor.isoWhiskerLeft (dsgMap F hb hp) (shiftEquiv (Dsg Y) (1 : ℤ)).unitIso ≪≫
    Functor.isoWhiskerRight e.symm (shiftFunctor (Dsg Y) (-1 : ℤ))⟩

end DCAG.SingularityCategory
