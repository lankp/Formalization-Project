/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
import Preliminaries.CommutativeAlgebra.CohenMacaulay.MvPolynomial

/-!
# Cohen-Macaulay rings as Cohen-Macaulay modules

## Main results

* `isCohenMacaulayRing_iff_isCohenMacaulay`: AxiomMath's two notions of a Cohen-Macaulay ring agree.
* `Module.IsCohenMacaulay.of_ringEquiv`: the notion is invariant under isomorphisms of rings.
* `Module.IsCohenMacaulay.of_isLocalization`: a localization of a Cohen-Macaulay ring is
  Cohen-Macaulay.
* `Module.IsCohenMacaulay.mvPolynomial`: a polynomial ring over a Cohen-Macaulay ring is
  Cohen-Macaulay.

## Tags

Cohen-Macaulay ring
-/

public section

open DCAG.CohenMacaulay.BaseFieldExtension

/-- A Noetherian ring is a Cohen-Macaulay ring if and only if it is a Cohen-Macaulay module over
itself. -/
theorem isCohenMacaulayRing_iff_isCohenMacaulay (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsCohenMacaulayRing R ↔ Module.IsCohenMacaulay R R := by
  rw [isCohenMacaulay_self_iff, IsCohenMacaulayRing]
  refine forall_congr' fun P ↦ forall_congr' fun _ ↦ ?_
  have hne : IsLocalRing.maximalIdeal (Localization.AtPrime P) •
      (⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P)) ≠ ⊤ := by
    simpa using (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top
  have h : localRingDepth (Localization.AtPrime P) = Module.depth (Localization.AtPrime P)
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P) := by
    rw [localRingDepth, Module.depth, ite_eq_right hne]
    exact le_antisymm (iSup_le fun s ↦ le_iSup₂_of_le s.val s.property le_rfl)
      (iSup_le fun rs ↦ iSup_le fun hrs ↦ le_iSup_of_le ⟨rs, hrs⟩ le_rfl)
  rw [IsCohenMacaulayLocalRingPropForm, h]
  rfl

namespace Module.IsCohenMacaulay

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The local ring at a prime ideal is Cohen-Macaulay if the one at its preimage under an
isomorphism is. -/
theorem _root_.Module.IsMaximalCohenMacaulay.of_comap_ringEquiv (e : R ≃+* R') (P : Ideal R')
    [P.IsPrime] (h : Module.IsMaximalCohenMacaulay (Localization.AtPrime (P.comap e))
      (Localization.AtPrime (P.comap e))) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime P) (Localization.AtPrime P) :=
  (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv
    (Localization.localRingEquiv (P.comap e) P e rfl)).1 h

/-- A ring isomorphic to a Cohen-Macaulay ring is Cohen-Macaulay. -/
theorem of_ringEquiv (e : R ≃+* R') (h : Module.IsCohenMacaulay R R) :
    Module.IsCohenMacaulay R' R' :=
  isCohenMacaulay_self_iff.2 fun P _ ↦ .of_comap_ringEquiv e P (isCohenMacaulay_self_iff.1 h _)

/-- A localization of a Cohen-Macaulay ring is Cohen-Macaulay. -/
theorem of_isLocalization [Algebra R R'] (T : Submonoid R) [IsLocalization T R']
    (h : Module.IsCohenMacaulay R R) : Module.IsCohenMacaulay R' R' := by
  refine isCohenMacaulay_self_iff.2 fun P _ ↦ ?_
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T
    (Localization.AtPrime P) P
  exact (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv (IsLocalization.algEquiv
    (P.comap (algebraMap R R')).primeCompl (Localization.AtPrime (P.comap (algebraMap R R')))
      (Localization.AtPrime P)).toRingEquiv).1 (isCohenMacaulay_self_iff.1 h _)

/-- The local ring at a prime ideal that comes from a Cohen-Macaulay localization is
Cohen-Macaulay. -/
theorem isMaximalCohenMacaulay_of_disjoint [Algebra R R'] (T : Submonoid R) [IsLocalization T R']
    (h : Module.IsCohenMacaulay R' R') (p : Ideal R) [hp : p.IsPrime]
    (hd : Disjoint (T : Set R) p) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have := IsLocalization.isPrime_of_isPrime_disjoint T R' p hp hd
  have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T
    (Localization.AtPrime (p.map (algebraMap R R'))) (p.map (algebraMap R R'))
  have h2 : (p.map (algebraMap R R')).comap (algebraMap R R') = p :=
    IsLocalization.under_map_of_isPrime_disjoint T R' hp hd
  simp only [h2] at h1
  exact (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime (p.map (algebraMap R R'))) _).toRingEquiv).1
    (isCohenMacaulay_self_iff.1 h _)

/-- A polynomial ring in finitely many variables over a Noetherian Cohen-Macaulay ring is
Cohen-Macaulay.  This is AxiomMath's
`Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial` (Tag 00ND). -/
theorem mvPolynomial [IsNoetherianRing R] (σ : Type*) [Finite σ]
    (h : Module.IsCohenMacaulay R R) :
    Module.IsCohenMacaulay (MvPolynomial σ R) (MvPolynomial σ R) :=
  isCohenMacaulay_self_iff.2 fun q _ ↦ .of_isLocalization_atPrime_mvPolynomial
    (isCohenMacaulay_self_iff.1 h) q _

end Module.IsCohenMacaulay
