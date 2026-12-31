/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift

/-!
# Morphisms between direct images as fractions

Let `f : Y ⟶ X` be a proper morphism to a Noetherian algebraic space, let `T ⊆ |X|` be closed, and
let `Φ^T_f` be the functor which `Rf_*` induces on the Verdier quotient of `D^b_{coh,|f|⁻¹(T)}(Y)`
by the kernel of `Rf_*`.  If `Φ^T_f` is full, then a morphism between direct images is a fraction of
direct images.  If `Φ^T_f` is moreover essentially surjective, then a morphism `N ⟶ Rf_* A` is
isomorphic, under `N`, to the direct image of a morphism `G ⟶ A`.

## Main results

* `DCAG.DirectImageLocalization.exists_isIso_map_and_map_comp_eq`: fractions.
* `DCAG.DirectImageLocalization.exists_iso_push_and_comp_map_eq`: the lift of `N ⟶ Rf_* A`.

## References

* [Lan26m] P. Lank, the proof of Theorem 6.6.

## Tags

derived direct image, Verdier quotient, calculus of fractions
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)} (hT : IsClosed T)

/-- Suppose that `Φ^T_f` is full.  Then every morphism `θ : Rf_* A₀ ⟶ Rf_* A` with `A₀` and `A` in
`D^b_{coh,|f|⁻¹(T)}(Y)` is a fraction: there are `s : G ⟶ A₀` such that `Rf_*(s)` is an isomorphism
and `γ : G ⟶ A` with `Rf_*(γ) = θ ∘ Rf_*(s)`. -/
theorem exists_isIso_map_and_map_comp_eq [(quotientPush f hX hf hT).Full]
    {A₀ A : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory}
    (θ : (supportedPush f hX hf hT).obj A₀ ⟶ (supportedPush f hX hf hT).obj A) :
    ∃ (G : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory) (s : G ⟶ A₀) (γ : G ⟶ A),
      IsIso ((supportedPush f hX hf hT).map s) ∧
      (supportedPush f hX hf hT).map s ≫ θ = (supportedPush f hX hf hT).map γ := by
  let e := quotientPushIso f hX hf hT
  obtain ⟨ψ, hψ⟩ := (quotientPush f hX hf hT).map_surjective
    (e.hom.app A₀ ≫ θ ≫ e.inv.app A)
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction (toSupportedQuotient f T)
    (supportedKernel f T).trW ψ
  have hφ' : (toSupportedQuotient f T).map φ.s ≫ ψ = (toSupportedQuotient f T).map φ.f :=
    hφ ▸ φ.map_s_comp_map (toSupportedQuotient f T) _
  refine ⟨φ.X', φ.s, φ.f, ?_, ?_⟩
  · have := Localization.inverts (toSupportedQuotient f T) (supportedKernel f T).trW φ.s φ.hs
    exact (NatIso.isIso_map_iff e φ.s).1 (inferInstanceAs
      (IsIso ((quotientPush f hX hf hT).map ((toSupportedQuotient f T).map φ.s))))
  · have h₁ := e.hom.naturality φ.s
    have h₂ := e.hom.naturality φ.f
    have h₃ := (Functor.map_comp _ _ _).symm.trans (congrArg (quotientPush f hX hf hT).map hφ')
    rw [hψ] at h₃
    rw [← cancel_epi (e.hom.app φ.X'), ← h₂, ← reassoc_of% h₁]
    refine Eq.trans ?_ (congrArg (· ≫ e.hom.app A) h₃)
    simp

/-- Suppose that `Φ^T_f` is essentially surjective and full.  Let `N ∈ D^b_{coh,T}(X)` and
`A ∈ D^b_{coh,|f|⁻¹(T)}(Y)`, and let `θ : N ⟶ Rf_* A` be a morphism.  Then there are an object `G`
of `D^b_{coh,|f|⁻¹(T)}(Y)`, an isomorphism `l : N ≅ Rf_* G` and a morphism `γ : G ⟶ A` such that
`Rf_*(γ) ∘ l = θ`. -/
theorem exists_iso_push_and_comp_map_eq [(quotientPush f hX hf hT).Full]
    [(quotientPush f hX hf hT).EssSurj] {N : D B S hS X} (hN : DbCohSupported X T N)
    {A : D B S hS Y} (hA : DbCohSupported Y (ptsMap f ⁻¹' T) A) (θ : N ⟶ (push f).obj A) :
    ∃ (G : D B S hS Y) (_ : DbCohSupported Y (ptsMap f ⁻¹' T) G) (l : N ≅ (push f).obj G)
      (γ : G ⟶ A), l.hom ≫ (push f).map γ = θ := by
  have := Localization.essSurj (toSupportedQuotient f T) (supportedKernel f T).trW
  let G₀ := (toSupportedQuotient f T).objPreimage
    ((quotientPush f hX hf hT).objPreimage ⟨N, hN⟩)
  let σ : (⟨N, hN⟩ : (DbCohSupported X T).FullSubcategory) ≅ (supportedPush f hX hf hT).obj G₀ :=
    ((quotientPush f hX hf hT).mapIso ((toSupportedQuotient f T).objObjPreimageIso _) ≪≫
      (quotientPush f hX hf hT).objObjPreimageIso _).symm ≪≫ (quotientPushIso f hX hf hT).app G₀
  obtain ⟨G, s, γ, hs, h⟩ := exists_isIso_map_and_map_comp_eq f hX hf hT (A := ⟨A, hA⟩)
    (σ.inv ≫ ObjectProperty.homMk θ)
  let l := σ ≪≫ (asIso ((supportedPush f hX hf hT).map s)).symm
  have hl : l.hom ≫ (supportedPush f hX hf hT).map γ = ObjectProperty.homMk θ := by
    simp [l, ← h]
  exact ⟨G.obj, G.property, (DbCohSupported X T).ι.mapIso l, γ.hom, congrArg (·.hom) hl⟩

end DCAG.DirectImageLocalization
