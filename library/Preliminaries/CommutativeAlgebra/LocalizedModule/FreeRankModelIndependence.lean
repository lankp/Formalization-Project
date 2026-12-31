/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalizedModule/FreeRankModelIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RingEquivTransport

/-!
# Freeness of a localized module

## Main results

* `Module.nonempty_linearEquiv_pi_of_isLocalizedModule_of_isLocalization`: whether a localized
  module is free of rank `r` does not depend on the choice of the localizations.
* `Module.nonempty_linearEquiv_pi_localizedModule_away_of_bijective`: the same along an isomorphism
  of the base ring, for the localization away from an element.
-/

@[expose] public section

universe u u' v v' w w'

/-- Let `A₁`, `A₂` be localizations of `S` at `p`, and `N₁`, `N₂` localizations of `M` at `p`. If
`N₁` is free of rank `r` over `A₁`, then `N₂` is free of rank `r` over `A₂`. -/
theorem Module.nonempty_linearEquiv_pi_of_isLocalizedModule_of_isLocalization
    {S : Type u} [CommRing S] (p : Submonoid S)
    {A₁ : Type u'} [CommRing A₁] [Algebra S A₁] [IsLocalization p A₁]
    {A₂ : Type v} [CommRing A₂] [Algebra S A₂] [IsLocalization p A₂]
    {M : Type v'} [AddCommGroup M] [Module S M]
    {N₁ : Type w} [AddCommGroup N₁] [Module S N₁] [Module A₁ N₁] [IsScalarTower S A₁ N₁]
    (f₁ : M →ₗ[S] N₁) [IsLocalizedModule p f₁]
    {N₂ : Type w'} [AddCommGroup N₂] [Module S N₂] [Module A₂ N₂] [IsScalarTower S A₂ N₂]
    (f₂ : M →ₗ[S] N₂) [IsLocalizedModule p f₂] (r : ℕ)
    (h : Nonempty (N₁ ≃ₗ[A₁] (Fin r → A₁))) :
    Nonempty (N₂ ≃ₗ[A₂] (Fin r → A₂)) := by
  obtain ⟨e⟩ := h
  let eA : A₂ ≃ₐ[S] A₁ := IsLocalization.algEquiv p A₂ A₁
  let g : N₂ ≃ₗ[S] N₁ := IsLocalizedModule.linearEquiv p f₂ f₁
  let ePi : (Fin r → A₁) ≃ₗ[S] (Fin r → A₂) :=
    LinearEquiv.piCongrRight fun _ ↦ eA.symm.toLinearEquiv
  let comp : N₂ ≃ₗ[S] (Fin r → A₂) :=
    g ≪≫ₗ (LinearEquiv.restrictScalars S e) ≪≫ₗ ePi
  exact ⟨comp.extendScalarsOfIsLocalization p A₂⟩

/-- Let `B → C` be bijective, `X` a `B`-module, `Y` a `C`-module and `X ≃ₗ[B] Y`. If `X_g` is free
of rank `r`, then so is the localization of `Y` away from the image of `g`. -/
theorem Module.nonempty_linearEquiv_pi_localizedModule_away_of_bijective
    {B : Type u} [CommRing B] {C : Type u'} [CommRing C] [Algebra B C]
    (hbij : Function.Bijective (algebraMap B C))
    {X : Type v} [AddCommGroup X] [Module B X]
    {Y : Type v'} [AddCommGroup Y] [Module B Y] [Module C Y] [IsScalarTower B C Y]
    (φ : X ≃ₗ[B] Y) (g : B) (r : ℕ)
    (h : Nonempty (LocalizedModule (Submonoid.powers g) X ≃ₗ[Localization.Away g]
      (Fin r → Localization.Away g))) :
    Nonempty (LocalizedModule (Submonoid.powers (algebraMap B C g)) Y
        ≃ₗ[Localization.Away (algebraMap B C g)]
      (Fin r → Localization.Away (algebraMap B C g))) := by
  set e : B ≃+* C := RingEquiv.ofBijective (algebraMap B C) hbij with he
  have hmap : (Submonoid.powers g).map e = Submonoid.powers (algebraMap B C g) :=
    Submonoid.map_powers e g
  have hA : ∀ b : B, algebraMap B (Localization.Away (algebraMap B C g)) b
      = algebraMap C (Localization.Away (algebraMap B C g)) (e b) := fun b ↦ by
    rfl
  have : IsLocalization (Submonoid.powers g) (Localization.Away (algebraMap B C g)) :=
    IsLocalization.of_ringEquiv_left e hmap hA
  have hp : ∀ s : B, s ∈ Submonoid.powers g ↔ e s ∈ Submonoid.powers (algebraMap B C g) := by
    refine fun s ↦ ⟨fun hs ↦ hmap ▸ Submonoid.mem_map_of_mem _ hs, fun hs ↦ ?_⟩
    obtain ⟨y, hy, hye⟩ := hmap.symm.le hs
    exact e.injective hye ▸ hy
  let f₂ : X →ₗ[B] LocalizedModule (Submonoid.powers (algebraMap B C g)) Y :=
    (LinearMap.restrictScalars B
      (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap B C g)) Y)) ∘ₗ φ.toLinearMap
  have : IsLocalizedModule (Submonoid.powers g) f₂ :=
    IsLocalizedModule.of_ringEquiv e hp
      (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap B C g)) Y) f₂
      φ.toAddEquiv (AddEquiv.refl _)
      (fun b x ↦ by
        change φ (b • x) = (algebraMap B C b) • φ x
        rw [IsScalarTower.algebraMap_smul, map_smul])
      (fun b m ↦ by
        change b • m = (algebraMap B C b) • m
        rw [IsScalarTower.algebraMap_smul]) fun _ ↦ rfl
  exact Module.nonempty_linearEquiv_pi_of_isLocalizedModule_of_isLocalization
    (Submonoid.powers g) (LocalizedModule.mkLinearMap (Submonoid.powers g) X) f₂ r h
