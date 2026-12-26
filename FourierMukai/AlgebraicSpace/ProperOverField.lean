/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Dimension.Charts
public import FourierMukai.BaseChange.BoundedCoherent.Coherent
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.HigherDirectImageUniformBound

/-!
# Proper algebraic spaces over a field

A proper algebraic space over a field satisfies the finiteness conditions used in the study of its
derived category.

## Main results

* `FourierMukai.AlgebraicSpace.isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType`: a
  proper algebraic space over a field is decent, quasi-compact and locally of finite type.
* `FourierMukai.AlgebraicSpace.isNoetherianSpace_fieldSpace`,
  `FourierMukai.AlgebraicSpace.isNoetherianSpace_of_isProperHom_fieldSpace`: the spectrum of a
  field, and a proper algebraic space over it, are Noetherian.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 6.5, proof.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- A proper algebraic space over a field is decent, quasi-compact and locally of finite type. -/
theorem isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType
    {Y : AlgebraicSpaces B S hS} {f : Y ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) :
    IsDecentSpace B S hS Y.1 ∧ IsQuasiCompactSpace B S hS Y.1 ∧
      IsLocallyOfFiniteType B S hS f.hom := by
  have hA : IsAffine ((BigFppfOver.toScheme B S hS).obj (fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  exact ⟨isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS Y.1 Y.2
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal Y.2
        (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS B.contains_terminal _ hA)
        (isQuasiCompact_of_isClosedImmersion' B S hS hf.1)),
    isQuasiCompactSpace_of_isQuasiCompact B S hS (fieldSpace hS hk σ).2
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hA) f.hom hf.2.1.2, hf.2.1.1⟩

/-- The spectrum of a field is a Noetherian algebraic space. -/
theorem isNoetherianSpace_fieldSpace :
    IsNoetherianSpace (fieldSpace hS hk σ) :=
  have hA : IsAffine ((BigFppfOver.toScheme B S hS).obj (fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hA,
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS B.contains_terminal _ hA,
    hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) _ (Iso.refl _)
      (inferInstanceAs (IsLocallyNoetherian (Spec (.of k))))⟩

/-- A proper algebraic space over a field is Noetherian. -/
theorem isNoetherianSpace_of_isProperHom_fieldSpace
    {Y : AlgebraicSpaces B S hS} {f : Y ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) :
    IsNoetherianSpace Y :=
  FourierMukai.BaseChange.isNoetherianSpace_of_isProperHom f isNoetherianSpace_fieldSpace hf

end FourierMukai.AlgebraicSpace
