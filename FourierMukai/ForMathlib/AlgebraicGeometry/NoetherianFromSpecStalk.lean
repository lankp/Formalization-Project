/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.PullbackFromSpecStalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# The base change of the spectrum of a local ring is locally Noetherian

Let `V ⟶ T` be a morphism of schemes with `V` locally Noetherian, and let `p` be a point of `T`.
Then `V ×_T Spec 𝒪_{T,p}` is locally Noetherian: it is covered by the spectra of localizations of
the rings of the affine open subschemes of `V` which lie over an affine open neighbourhood of `p`.
No finiteness of `V ⟶ T` is assumed.

## Main results

* `AlgebraicGeometry.Scheme.isLocallyNoetherian_of_isPullback_fromSpecStalk`: the statement above.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {T V W : Scheme.{u}} {p : T} {c : V ⟶ T} {h : W ⟶ V} {k : W ⟶ Spec (T.presheaf.stalk p)}

/-- For affine schemes `T` and `V` with `Γ(V)` Noetherian, the scheme `V ×_T Spec 𝒪_{T,p}` is affine
and its ring of global sections, a localization of `Γ(V)`, is Noetherian. -/
theorem isAffine_and_isNoetherianRing_of_isPullback_fromSpecStalk [IsAffine T] [IsAffine V]
    [IsNoetherianRing Γ(V, ⊤)] (sq : IsPullback h k c (T.fromSpecStalk p)) :
    IsAffine W ∧ IsNoetherianRing Γ(W, ⊤) := by
  obtain ⟨N, hN⟩ := exists_isLocalization_appTop_of_isPullback_fromSpecStalk T p sq
  let := h.appTop.hom.toAlgebra
  exact ⟨.of_isPullback sq, IsLocalization.isNoetherianRing N Γ(W, ⊤) inferInstance⟩

/-- The spectrum of the local ring of `T` at a point `j x` of an open subscheme `j : O ⟶ T` has the
same base change to a scheme over `O` as to the scheme regarded over `T`. -/
theorem exists_isPullback_fromSpecStalk_of_isOpenImmersion {O : Scheme.{u}} (j : O ⟶ T)
    [IsOpenImmersion j] (x : O) {k : W ⟶ Spec (T.presheaf.stalk (j x))} {a : V ⟶ O}
    (ha : a ≫ j = c) (sq : IsPullback h k c (T.fromSpecStalk (j x))) :
    ∃ k', IsPullback h k' a (O.fromSpecStalk x) := by
  have : IsIso (j.stalkMap x) := LocallyRingedSpace.IsOpenImmersion.stalk_iso j.toLRSHom x
  have hj : inv (Spec.map (j.stalkMap x)) ≫ O.fromSpecStalk x ≫ j = T.fromSpecStalk (j x) :=
    (IsIso.inv_comp_eq _).2 (SpecMap_stalkMap_fromSpecStalk j).symm
  have w : h ≫ a = (k ≫ inv (Spec.map (j.stalkMap x))) ≫ O.fromSpecStalk x := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, Category.assoc, ha, hj, sq.w]
  refine ⟨_, ⟨w⟩, ⟨PullbackCone.isLimitOfFactors c (O.fromSpecStalk x ≫ j) j _ _ ha rfl _
    (IsPullback.of_iso sq (Iso.refl _) (Iso.refl _) (asIso (Spec.map (j.stalkMap x))).symm
      (Iso.refl _) ?_ ?_ ?_ ?_).isLimit⟩⟩
  all_goals simp [← hj]

/-- **The base change of the spectrum of a local ring.**  If `V` is locally Noetherian, then
`V ×_T Spec 𝒪_{T,p}` is locally Noetherian, for every morphism `V ⟶ T` and every point `p` of
`T`. -/
theorem isLocallyNoetherian_of_isPullback_fromSpecStalk [IsLocallyNoetherian V]
    (sq : IsPullback h k c (T.fromSpecStalk p)) : IsLocallyNoetherian W := by
  obtain ⟨_, ⟨(O : T.Opens), hO, rfl⟩, hp, -⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ p) isOpen_univ
  have key (w : W) : ∃ U : W.affineOpens, w ∈ U.1 ∧ IsNoetherianRing Γ(W, U) := by
    have hw : h w ∈ c ⁻¹ᵁ O := by
      have hs : T.fromSpecStalk p (k w) ⤳ p := T.range_fromSpecStalk.le ⟨k w, rfl⟩
      have he : c (h w) = T.fromSpecStalk p (k w) := by
        rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
      have hO : c (h w) ∈ O := he ▸ hs.mem_open O.2 hp
      exact hO
    obtain ⟨_, ⟨(A : V.Opens), hA, rfl⟩, hwA, (hAO : A ≤ c ⁻¹ᵁ O)⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open hw (c ⁻¹ᵁ O).2
    have : IsAffine O := hO
    have : IsAffine A := hA
    have : IsNoetherianRing Γ(A, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top A.toScheme⟩
    obtain ⟨k', sq'⟩ := exists_isPullback_fromSpecStalk_of_isOpenImmersion O.ι (⟨p, hp⟩ : O)
      (a := V.homOfLE hAO ≫ c ∣_ O) (c := A.ι ≫ c)
      (by rw [Category.assoc, morphismRestrict_ι, homOfLE_ι_assoc])
      ((isPullback_morphismRestrict h A).paste_vert sq)
    obtain ⟨hU, hUN⟩ := isAffine_and_isNoetherianRing_of_isPullback_fromSpecStalk sq'
    exact ⟨⟨h ⁻¹ᵁ A, hU⟩, hwA, isNoetherianRing_of_ringEquiv Γ(h ⁻¹ᵁ A, ⊤)
      (h ⁻¹ᵁ A).topIso.commRingCatIsoToRingEquiv⟩
  choose U hwU hU using key
  exact isLocallyNoetherian_of_affine_cover (S := U)
    (top_unique fun w _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨w, hwU w⟩) hU

end AlgebraicGeometry.Scheme
