/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# The base change of the spectrum of a local ring

Let `T` and `U` be affine schemes, `p` a point of `T` and `U ⟶ T` a morphism.  The projection
`U ×_T Spec 𝒪_{T,p} ⟶ U` is a morphism of affine schemes induced by a localization of rings: with
`T = Spec R` and `U = Spec A`, it is `Spec (A ⊗_R R_p) ⟶ Spec A`, and `A ⊗_R R_p` is the
localization of `A` at the image of `R ∖ p`.

## Main results

* `AlgebraicGeometry.Scheme.isLocalization_appTop_fromSpecStalk`: `Γ(T) ⟶ Γ(Spec 𝒪_{T,p})` is the
  localization at the prime `p`.
* `AlgebraicGeometry.Scheme.exists_isLocalization_appTop_of_isPullback_fromSpecStalk`: the statement
  above.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u}) [IsAffine T] (p : T)

/-- For an affine scheme `T` and a point `p`, the ring map `Γ(T) ⟶ Γ(Spec 𝒪_{T,p})` is the
localization of `Γ(T)` at the prime ideal of `p`. -/
theorem isLocalization_appTop_fromSpecStalk :
    letI := (T.fromSpecStalk p).appTop.hom.toAlgebra
    IsLocalization.AtPrime Γ(Spec (T.presheaf.stalk p), ⊤)
      ((isAffineOpen_top T).primeIdealOf ⟨p, trivial⟩).asIdeal := by
  let := T.presheaf.algebra_section_stalk (U := ⊤) ⟨p, trivial⟩
  have h : IsLocalization.AtPrime (T.presheaf.stalk p) _ :=
    (isAffineOpen_top T).isLocalization_stalk ⟨p, trivial⟩
  let e := (ΓSpecIso (T.presheaf.stalk p)).symm.commRingCatIsoToRingEquiv
  have h' := (IsLocalization.isLocalization_iff_of_ringEquiv _ e).1 h
  convert h' using 1
  refine congrArg RingHom.toAlgebra (congrArg CommRingCat.Hom.hom ?_)
  rw [fromSpecStalk_appTop]
  exact congrArg (T.presheaf.germ ⊤ p trivial ≫ ·)
    ((congrArg ((ΓSpecIso _).inv ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _))

/-- For affine schemes `T` and `U`, a morphism `a : U ⟶ T` and a point `p` of `T`, the base change
`P ⟶ U` of `Spec 𝒪_{T,p} ⟶ T` is on rings a localization `Γ(U) ⟶ Γ(P)`. -/
theorem exists_isLocalization_appTop_of_isPullback_fromSpecStalk {U P : Scheme.{u}} [IsAffine U]
    {a : U ⟶ T} {h : P ⟶ U} {k : P ⟶ Spec (T.presheaf.stalk p)}
    (sq : IsPullback h k a (T.fromSpecStalk p)) :
    ∃ N : Submonoid Γ(U, ⊤), @IsLocalization _ _ N Γ(P, ⊤) _ h.appTop.hom.toAlgebra := by
  have po := isPushout_appTop_of_isPullback sq
  let := a.appTop.hom.toAlgebra
  let := (T.fromSpecStalk p).appTop.hom.toAlgebra
  let := h.appTop.hom.toAlgebra
  let := k.appTop.hom.toAlgebra
  let := (a.appTop ≫ h.appTop).hom.toAlgebra
  have : IsScalarTower Γ(T, ⊤) Γ(U, ⊤) Γ(P, ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(T, ⊤) Γ(Spec (T.presheaf.stalk p), ⊤) Γ(P, ⊤) :=
    .of_algebraMap_eq fun x ↦ congrArg (fun f ↦ f.hom x) po.w
  have hloc := isLocalization_appTop_fromSpecStalk T p
  exact ⟨_, (Algebra.isLocalization_iff_isPushout
    ((isAffineOpen_top T).primeIdealOf ⟨p, trivial⟩).asIdeal.primeCompl
      Γ(Spec (T.presheaf.stalk p), ⊤)).2 (CommRingCat.isPushout_iff_isPushout.1 po)⟩

end AlgebraicGeometry.Scheme
