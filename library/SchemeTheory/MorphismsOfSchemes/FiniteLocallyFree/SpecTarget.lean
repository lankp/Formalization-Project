/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/SpecTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Finite locally free morphisms to the spectrum of a ring

## Main results

* `DCAG.Morphisms.isFiniteLocallyFree_iff_of_specTarget`: a morphism to `Spec R` is finite locally
  free if and only if it is finite, flat and locally of finite presentation.
* `DCAG.Morphisms.sheafOfModules_isFiniteLocallyFree_iff_module`: for an affine morphism to `Spec
  R`, the direct image of the structure sheaf is finite locally free if and only if the `R`-module
  of global sections is.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Morphisms

/-- For an affine morphism `X ⟶ Spec R`, the direct image of the structure sheaf is finite locally
free if and only if `Γ(X, ⊤)` is a finite locally free `R`-module. -/
theorem sheafOfModules_isFiniteLocallyFree_iff_module {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) [IsAffineHom f] :
    letI := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} (pushforwardStructureSheaf f) ↔
      Module.IsFiniteLocallyFree ↑R ↑Γ(X, ⊤) := by
  let : Algebra ↑R ↑Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
  let M : (Spec R).Modules := pushforwardStructureSheaf f
  have hqc : M.IsQuasicoherent := by
    have := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
    exact DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
      f _
  have hIso : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hqc
  let : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) := hIso
  let e : M ≅ AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M) :=
    (asIso (Scheme.Modules.fromTildeΓ (R := R) M)).symm
  constructor
  · intro hM
    have h₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
        (AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M)) :=
      SheafOfModules.IsFiniteLocallyFree.of_iso e
    have h₂ : Scheme.Modules.IsFiniteLocallyFree
        (AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M)) :=
      (Scheme.Modules.isFiniteLocallyFree_iff _).mpr h₁
    exact (AlgebraicGeometry.isFiniteLocallyFree_tilde_iff ↑R ↑(moduleSpecΓFunctor.obj M)).mp h₂
  · intro hmod
    have h₂ : Scheme.Modules.IsFiniteLocallyFree
        (AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M)) :=
      (AlgebraicGeometry.isFiniteLocallyFree_tilde_iff ↑R ↑(moduleSpecΓFunctor.obj M)).mpr hmod
    have h₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
        (AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M)) :=
      (Scheme.Modules.isFiniteLocallyFree_iff _).mp h₂
    exact SheafOfModules.IsFiniteLocallyFree.of_iso e.symm

/-- A morphism from an affine scheme to `Spec R` has a property given by a property of ring maps if
and only if the ring map `R ⟶ Γ(X, ⊤)` has the latter. -/
private theorem iff_comp_ΓSpecIso_inv {P : MorphismProperty Scheme.{u}}
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    (hQ : RingHom.RespectsIso Q) {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)
    [IsAffine X] : P f ↔ Q ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom := by
  rw [HasRingHomProperty.iff_of_isAffine (P := P), CommRingCat.hom_comp]
  exact (hQ.cancel_left_isIso (Scheme.ΓSpecIso R).inv f.appTop).symm

/-- A morphism from an affine scheme to `Spec R` is finite locally free if and only if it is finite,
flat and locally of finite presentation. -/
private theorem isFiniteLocallyFree_iff_aux {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) [IsAffineHom f] [IsAffine X] :
    IsFiniteLocallyFree f ↔
      IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f := by
  have h₁ : IsFiniteLocallyFree f ↔
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} (pushforwardStructureSheaf f) := by
    rw [isFiniteLocallyFree_iff]
    exact and_iff_right ‹IsAffineHom f›
  have hF : IsFinite f ↔ RingHom.Finite ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom := by
    have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) (arrowIsoSpecΓOfIsAffine f),
      IsFinite.SpecMap_iff, CommRingCat.hom_comp]
    exact (RingHom.finite_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso R).inv f.appTop).symm
  have hFl := iff_comp_ΓSpecIso_inv (P := @Flat) RingHom.Flat.respectsIso f
  have hP := iff_comp_ΓSpecIso_inv (P := @LocallyOfFinitePresentation)
    RingHom.finitePresentation_respectsIso f
  rw [h₁, sheafOfModules_isFiniteLocallyFree_iff_module f, hF, hFl, hP]
  algebraize [((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom]
  rw [Module.isFiniteLocallyFree_iff]
  constructor
  · rintro ⟨hfp, hflat⟩
    have hfin : Module.Finite ↑R ↑Γ(X, ⊤) := by infer_instance
    exact ⟨hfin, hflat,
      (Module.FinitePresentation.iff_finitePresentation_of_finite ↑R ↑Γ(X, ⊤)).mp hfp⟩
  · rintro ⟨hfin, hflat, halgfp⟩
    have : Module.Finite ↑R ↑Γ(X, ⊤) := hfin
    have : Algebra.FinitePresentation ↑R ↑Γ(X, ⊤) := halgfp
    exact ⟨Module.FinitePresentation.of_finite_of_finitePresentation ↑R ↑Γ(X, ⊤), hflat⟩

/-- **Stacks 02KB, for an affine target.** A morphism to the spectrum of a ring is finite locally
free if and only if it is finite, flat and locally of finite presentation. -/
theorem isFiniteLocallyFree_iff_of_specTarget {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) :
    IsFiniteLocallyFree f ↔
      IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsAffineHom f := h.toIsAffineHom
    have : IsAffine X := isAffine_of_isAffineHom f
    exact (isFiniteLocallyFree_iff_aux f).mp h
  · have : IsFinite f := h.1
    have : IsAffineHom f := inferInstance
    have : IsAffine X := isAffine_of_isAffineHom f
    exact (isFiniteLocallyFree_iff_aux f).mpr h

end DCAG.Morphisms

end
