/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/BasicOpenLocalization.lean
StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.Schemes.RelativeMayerVietoris.Qcoh

/-!
# Sections of a quasi-coherent module over a basic open

Let `W` be a quasi-compact and quasi-separated open of a scheme, `M` a quasi-coherent module and `g
∈ Γ(X, W)`.  Then `Γ(M, D(g))` is the localization of `Γ(M, W)` at the powers of `g`: the direct
image of `M|_W` along `W ⟶ Spec Γ(X, W)` is quasi-coherent, and its sections over the basic open of
`g` are `Γ(M, D(g))`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictBasicOpenₗ`: the restriction `Γ(M, U) ⟶ Γ(M, D(f))` as a
  `Γ(X, U)`-linear map.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLocalizedModule_basicOpen_of_isCompact`: the localization.
* `AlgebraicGeometry.Scheme.Modules.exists_res_eq_pow_smul_of_isCompact`: a section over `U ∩ D(g)`
  extends to `U` after multiplication by a power of `g`.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
-/

@[expose] public section

open CategoryTheory DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The restriction `Γ(M, U) ⟶ Γ(M, D(f))` as a `Γ(X, U)`-linear map, for a module structure on the
target that comes from the one over `Γ(X, D(f))`. -/
noncomputable def restrictBasicOpenₗ (M : X.Modules) {U : X.Opens} (f : Γ(X, U))
    [Module Γ(X, U) Γ(M, X.basicOpen f)]
    [IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)] :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen f) where
  toFun x := M.presheaf.map (homOfLE (X.basicOpen_le f)).op x
  map_add' := map_add _
  map_smul' r x := (M.map_smul (homOfLE (X.basicOpen_le f)) r x).trans
    (algebraMap_smul Γ(X, X.basicOpen f) r (M.presheaf.map (homOfLE (X.basicOpen_le f)).op x))

/-- The direct image of `M|_W` along `W ⟶ Spec Γ(X, W)`. -/
private noncomputable abbrev affinization (M : X.Modules) (W : X.Opens) :
    (Spec Γ(X, W)).Modules :=
  (pushforward W.toSpecΓ).obj (M.restrict W.ι)

private theorem image_preimage_le (W : X.Opens) (V : (Spec Γ(X, W)).Opens) :
    W.ι ''ᵁ (W.toSpecΓ ⁻¹ᵁ V) ≤ W :=
  W.ι_image_le _

/-- An element of `Γ(X, W)` acts on the sections of the direct image by its restriction. -/
private theorem affinization_smul (M : X.Modules) (W : X.Opens) (V : (Spec Γ(X, W)).Opens)
    (r : Γ(X, W)) (x : Γ(affinization M W, V)) :
    (M.restrictAppIso W.ι (W.toSpecΓ ⁻¹ᵁ V)).hom (r • x) =
      X.presheaf.map (homOfLE (image_preimage_le W V)).op r •
        (M.restrictAppIso W.ι (W.toSpecΓ ⁻¹ᵁ V)).hom x := by
  have h : (Scheme.ΓSpecIso Γ(X, W)).inv ≫ (Spec Γ(X, W)).presheaf.map V.leTop.op ≫
      W.toSpecΓ.app V ≫ (W.ι.appIso _).inv =
        X.presheaf.map (homOfLE (image_preimage_le W V)).op := by
    have h₀ : (Scheme.ΓSpecIso Γ(X, W)).inv ≫ W.toSpecΓ.appTop = W.topIso.inv := by
      rw [Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
    have h₁ : (Spec Γ(X, W)).presheaf.map V.leTop.op ≫ W.toSpecΓ.app V =
        W.toSpecΓ.appTop ≫ W.toScheme.presheaf.map (homOfLE le_top).op :=
      W.toSpecΓ.naturality _
    rw [reassoc_of% h₁, reassoc_of% h₀, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appIso]
    exact (X.presheaf.map_comp (homOfLE (W.ι_image_le ⊤)).op
      (homOfLE (W.ι.image_mono le_top)).op).symm
  exact congr($h r • (M.restrictAppIso W.ι (W.toSpecΓ ⁻¹ᵁ V)).hom x)

/-- Sections of the direct image over `V` are the sections of `M` over the preimage of `V`. -/
private noncomputable def affinizationSections (M : X.Modules) {W U : X.Opens}
    {V : (Spec Γ(X, W)).Opens} (h : U = W.ι ''ᵁ (W.toSpecΓ ⁻¹ᵁ V)) (hU : U ≤ W)
    [Module Γ(X, W) Γ(M, U)]
    (hs : ∀ (r : Γ(X, W)) (x : Γ(M, U)), r • x = X.presheaf.map (homOfLE hU).op r • x) :
    Γ(affinization M W, V) ≃ₗ[Γ(X, W)] Γ(M, U) where
  __ := (M.restrictAppIso W.ι (W.toSpecΓ ⁻¹ᵁ V) ≪≫
    M.presheaf.mapIso (eqToIso h).op).addCommGroupIsoToAddEquiv
  map_smul' r x := by
    refine (congrArg (M.presheaf.map (eqToHom h).op) (affinization_smul M W V r x)).trans
      ((M.map_smul (eqToHom h) _ _).trans ?_)
    rw [← Functor.map_comp_apply]
    exact (hs r _).symm

/-- **Sections over a basic open.**  Over a quasi-compact and quasi-separated open `W`, the
restriction `Γ(M, W) ⟶ Γ(M, D(g))` is the localization at the powers of `g`. -/
theorem isLocalizedModule_basicOpen_of_isCompact (M : X.Modules) [M.IsQuasicoherent]
    {W : X.Opens} (hW : IsCompact (W : Set X)) (hsep : IsQuasiSeparated (W : Set X))
    (g : Γ(X, W)) [Module Γ(X, W) Γ(M, X.basicOpen g)]
    [IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) Γ(M, X.basicOpen g)] :
    IsLocalizedModule (Submonoid.powers g) (restrictBasicOpenₗ M g) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have : QuasiSeparatedSpace W := (isQuasiSeparated_iff_quasiSeparatedSpace _ W.2).mp hsep
  have : (M.restrict W.ι).IsQuasicoherent := isQuasicoherent_restrictFunctor W.ι M
  have : (affinization M W).IsQuasicoherent := inferInstance
  let D : (Spec Γ(X, W)).Opens := PrimeSpectrum.basicOpen g
  have hD : X.basicOpen g = W.ι ''ᵁ (W.toSpecΓ ⁻¹ᵁ D) := by
    rw [Scheme.Opens.toSpecΓ_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (X.basicOpen_le g)]
  let e₁ := affinizationSections M (W := W) (V := ⊤) (U := W) (by simp) le_rfl fun r x ↦ by
    rw [show (homOfLE (le_refl W)).op = 𝟙 _ from rfl, X.presheaf.map_id]; rfl
  let e₂ := affinizationSections M (V := D) (U := X.basicOpen g)
    hD (X.basicOpen_le g) fun r x ↦ (algebraMap_smul Γ(X, X.basicOpen g) r x).symm
  have h : IsLocalizedModule (Submonoid.powers g)
      (specRestrictₗ (affinization M W) (le_top : D ≤ ⊤)) :=
    specIsLocalizedModule _ g rfl
  have he : restrictBasicOpenₗ M g ∘ₗ e₁.toLinearMap =
      e₂.toLinearMap ∘ₗ specRestrictₗ (affinization M W) (le_top : D ≤ ⊤) :=
    LinearMap.ext fun y ↦ (Functor.map_comp_apply M.presheaf _ _ y).symm.trans
      (Functor.map_comp_apply M.presheaf
        (homOfLE (W.ι.image_mono (W.toSpecΓ.preimage_mono (le_top : D ≤ ⊤)))).op (eqToHom hD).op y)
  rw [← IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers g) e₁.toLinearMap
    e₁.bijective, he]
  exact .of_linearEquiv (Submonoid.powers g) _ e₂

/-- **Extension of sections.**  A section over `U ∩ D(g)`, for a quasi-compact open `U` of a
quasi-separated open `W`, is the restriction of a section over `U` after multiplication by a power
of `g`. -/
theorem exists_res_eq_pow_smul_of_isCompact (M : X.Modules) [M.IsQuasicoherent] {W : X.Opens}
    (g : Γ(X, W)) (hsep : IsQuasiSeparated (W : Set X)) (U : X.Opens)
    (hU : IsCompact (U : Set X)) (hUW : U ≤ W) (y : Γ(M, U ⊓ X.basicOpen g)) :
    ∃ (x : Γ(M, U)) (n : ℕ),
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ X.basicOpen g ≤ U)).op x =
        X.presheaf.map (homOfLE ((inf_le_left : U ⊓ X.basicOpen g ≤ U).trans hUW)).op g ^ n •
          y := by
  set f := X.presheaf.map (homOfLE hUW).op g
  have hD : X.basicOpen f = U ⊓ X.basicOpen g := X.basicOpen_res g (homOfLE hUW).op
  let := moduleOfLE M (X.basicOpen_le f)
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have := isLocalizedModule_basicOpen_of_isCompact M hU (hsep.of_subset hUW) f
  obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (restrictBasicOpenₗ M f) (M.presheaf.map (homOfLE hD.le).op y)
  have hf : X.presheaf.map (homOfLE hD.ge).op
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n)) =
        X.presheaf.map (homOfLE (inf_le_left.trans hUW)).op g ^ n := by
    rw [map_pow, map_pow, ← Functor.map_comp_apply]
    exact congrArg (· ^ n) (Functor.map_comp_apply X.presheaf (homOfLE hUW).op _ g).symm
  have hy : M.presheaf.map (homOfLE hD.ge).op (M.presheaf.map (homOfLE hD.le).op y) = y := by
    rw [← Functor.map_comp_apply]
    exact congr($(M.presheaf.map_id _) y)
  refine ⟨x, n, ?_⟩
  calc
    _ = M.presheaf.map (homOfLE hD.ge).op (restrictBasicOpenₗ M f x) :=
      Functor.map_comp_apply M.presheaf (homOfLE (X.basicOpen_le f)).op (homOfLE hD.ge).op x
    _ = X.presheaf.map (homOfLE hD.ge).op (X.presheaf.map (homOfLE (X.basicOpen_le f)).op (f ^ n)) •
          M.presheaf.map (homOfLE hD.ge).op (M.presheaf.map (homOfLE hD.le).op y) :=
      (congrArg _ hx.symm).trans (M.map_smul _ _ _)
    _ = _ := congr($hf • $hy)

end AlgebraicGeometry.Scheme.Modules

end
