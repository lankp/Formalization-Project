/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentSheafCorepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentLocalization
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafAffine
public import SchemeTheory.Schemes.QcohLimits.Sections

/-!
# Morphisms from the pullback of the cotangent sheaf and derivations

Let `f : X ⟶ S` be a morphism of schemes, `W` an affine open of `X`, `a : T ⟶ X` a morphism with
image in `W`, and `N` a sheaf of modules on `T`. A morphism `a^* Ω_{X/S} ⟶ N` gives a derivation of
`Γ(X, W)` with values in `Γ(T, N)` and is determined by it.

## Main results

* `DCAG.Smooth.pullbackCotangentSheaf_hom_ext`: the morphism is determined by the derivation.
* `DCAG.Smooth.cotangentSheaf_hom_ext`: morphisms from `Ω_{X/S}` are determined by their
  derivations.
* `DCAG.Smooth.eq_zero_of_leibniz_basicOpen`: a map on the sections over a basic open of `W` that
  satisfies the Leibniz rule and vanishes on the sections over `W` is zero.
* `DCAG.Smooth.section_ext_of_restrict_basicOpen`: sections of `N` are determined on the preimages
  of basic opens of `W`.

## References

* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 04BL](https://stacks.math.columbia.edu/tag/04BL)
* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Sheaves.RingedSpaceDifferentials

universe u

namespace DCAG.Smooth

open AlgebraicGeometry.QcohLimits (app_naturality)

/-! ### Naturality of sections of sheaves of modules -/

section Naturality

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X)

/-- The universal differential commutes with restriction of sections. -/
theorem universalD_map {U V : X.Opens} (hVU : V ≤ U) (x : Γ(X, U)) :
    universalD f V ((X.presheaf.map (homOfLE hVU).op).hom x)
      = (cotangentSheaf f).presheaf.map (homOfLE hVU).op (universalD f U x) :=
  (universalDerivation (ringedSpaceHom f)).d_map (homOfLE hVU).op x

/-- Over the preimage of an open, the pullback of the universal differential is the unit of `a^* ⊣
a_*` applied to the universal differential. -/
theorem pullbackD_self (V : X.Opens) (x : Γ(X, V)) :
    pullbackD f a V (le_refl (a ⁻¹ᵁ V)) x
      = (pullbackCotangentUnitApp f a V).hom (universalD f V x) := by
  rw [pullbackD_apply, show (homOfLE (le_refl (a ⁻¹ᵁ V))) = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The pullback of the universal differential commutes with restriction of sections. -/
theorem pullbackD_map {U V : X.Opens} (hVU : V ≤ U) (x : Γ(X, U)) :
    pullbackD f a V (le_refl (a ⁻¹ᵁ V)) ((X.presheaf.map (homOfLE hVU).op).hom x)
      = (pullbackCotangentSheaf f a).presheaf.map
          (homOfLE ((Opens.map a.base).map (homOfLE hVU)).le).op
          (pullbackD f a U (le_refl (a ⁻¹ᵁ U)) x) := by
  rw [pullbackD_self, pullbackD_self, universalD_map f hVU x]
  exact app_naturality (pullbackCotangentUnit f a) hVU (universalD f U x)

end Naturality

/-! ### The adjoint description of a morphism out of `a^*Ω_{X/S}` -/

section Adjoint

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (N : T.Modules)

/-- The morphism `Ω_{X/S} ⟶ a_* N` adjoint to `φ` is the unit of `a^* ⊣ a_*` followed by `a_* φ`. -/
theorem pullbackCotangentSheafHomEquiv_eq (φ : pullbackCotangentSheaf f a ⟶ N) :
    pullbackCotangentSheafHomEquiv f a N φ
      = pullbackCotangentUnit f a ≫ (Scheme.Modules.pushforward a).map φ :=
  Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction a) _ _ _

/-- The formula of `pullbackCotangentSheafHomEquiv_eq` on sections. -/
theorem pullbackCotangentSheafHomEquiv_app (φ : pullbackCotangentSheaf f a ⟶ N) (U : X.Opens)
    (s : Γ(cotangentSheaf f, U)) :
    (pullbackCotangentSheafHomEquiv f a N φ).app U s
      = φ.app (a ⁻¹ᵁ U) ((pullbackCotangentUnitApp f a U).hom s) :=
  congrArg (fun k => k.app U s) (pullbackCotangentSheafHomEquiv_eq f a N φ)

/-- Two morphisms from `Ω_{X/S}` with the same derivation are equal (uniqueness in Stacks 04BL). -/
theorem cotangentSheaf_hom_ext {F : X.Modules} {k₁ k₂ : cotangentSheaf f ⟶ F}
    (h : (universalDerivation (ringedSpaceHom f)).postcomp k₁.val
      = (universalDerivation (ringedSpaceHom f)).postcomp k₂.val) : k₁ = k₂ := by
  obtain ⟨_, _, huniq⟩ := DCAG.Sheaves.Differentials.universalDerivation_isUniversal
    (inverseImageSheaf (ringedSpaceHom f)) _ (inverseImageStructureMap (ringedSpaceHom f)) F
    ((universalDerivation (ringedSpaceHom f)).postcomp k₁.val)
  exact (huniq k₁ rfl).trans (huniq k₂ h.symm).symm

/-- The Leibniz rule for the derivation of a morphism `φ : a^* Ω_{X/S} ⟶ N`. -/
theorem app_pullbackD_mul (φ : pullbackCotangentSheaf f a ⟶ N) (V : X.Opens)
    (b₁ b₂ : Γ(X, V)) :
    φ.app (a ⁻¹ᵁ V) (pullbackD f a V (le_refl (a ⁻¹ᵁ V)) (b₁ * b₂))
      = (a.appLE V (a ⁻¹ᵁ V) le_rfl).hom b₁ •
            φ.app (a ⁻¹ᵁ V) (pullbackD f a V (le_refl (a ⁻¹ᵁ V)) b₂)
          + (a.appLE V (a ⁻¹ᵁ V) le_rfl).hom b₂ •
            φ.app (a ⁻¹ᵁ V) (pullbackD f a V (le_refl (a ⁻¹ᵁ V)) b₁) := by
  rw [pullbackD_mul' f a V (le_refl (a ⁻¹ᵁ V)) b₁ b₂, map_add,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]

end Adjoint

/-! ### Locality of sections along the preimages of basic opens -/

section Locality

variable {X T : Scheme.{u}} (a : T ⟶ X) (N : T.Modules) {W : X.Opens}

/-- If the image of `a` lies in the affine open `W`, the preimage of an open `V` is covered by the
preimages of the basic opens of `W` contained in `V`. -/
theorem preimage_le_iSup_preimage_basicOpen (hW : IsAffineOpen W)
    (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W) (V : X.Opens) :
    a ⁻¹ᵁ V ≤ ⨆ g : {g : Γ(X, W) // X.basicOpen g ≤ V}, a ⁻¹ᵁ X.basicOpen g.1 := by
  intro t ht
  obtain ⟨g, hg₁, hg₂⟩ := hW.exists_basicOpen_le (V := V) ⟨a.base t, ht⟩
    (hUW (Opens.mem_top t))
  exact Opens.mem_iSup.mpr ⟨⟨g, hg₁⟩, hg₂⟩

/-- If the image of `a` lies in the affine open `W`, a section of `N` over the preimage of `V` is
determined by its restrictions to the preimages of the basic opens of `W` contained in `V`. -/
theorem section_ext_of_restrict_basicOpen (hW : IsAffineOpen W)
    (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W) (V : X.Opens) (s t : Γ(N, a ⁻¹ᵁ V))
    (h : ∀ (g : Γ(X, W)) (hg : X.basicOpen g ≤ V),
      N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op s
        = N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE hg)).le).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩
    (fun g : {g : Γ(X, W) // X.basicOpen g ≤ V} ↦ a ⁻¹ᵁ X.basicOpen g.1)
    (a ⁻¹ᵁ V) (fun g ↦ homOfLE ((Opens.map a.base).map (homOfLE g.2)).le)
    (preimage_le_iSup_preimage_basicOpen a hW hUW V) s t fun g ↦ h g.1 g.2

/-- A map from the sections over a basic open of an affine open `W` to those of `N` over its
preimage that satisfies the Leibniz rule and vanishes on the sections restricted from `W` is zero.
-/
theorem eq_zero_of_leibniz_basicOpen (hW : IsAffineOpen W) (g : Γ(X, W))
    (e : Γ(X, X.basicOpen g) → Γ(N, a ⁻¹ᵁ X.basicOpen g))
    (hmul : ∀ x y : Γ(X, X.basicOpen g),
      e (x * y) = (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom x • e y
        + (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom y • e x)
    (hzero : ∀ b : Γ(X, W), e ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b) = 0)
    (x : Γ(X, X.basicOpen g)) : e x = 0 := by
  let := moduleAppLE a N (le_refl (a ⁻¹ᵁ X.basicOpen g))
  let := moduleAppLE a N ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le
  have := hW.isLocalization_basicOpen g
  have key : X.presheaf.map (homOfLE (X.basicOpen_le g)).op ≫
      a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl
      = a.appLE W (a ⁻¹ᵁ X.basicOpen g)
        ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le := a.map_appLE _ _
  have : IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) Γ(N, a ⁻¹ᵁ X.basicOpen g) :=
    IsScalarTower.of_algebraMap_smul fun c n ↦ by
      change (a.appLE (X.basicOpen g) (a ⁻¹ᵁ X.basicOpen g) le_rfl).hom
            ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom c) • n
          = (a.appLE W (a ⁻¹ᵁ X.basicOpen g)
              ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le).hom c • n
      rw [← CommRingCat.comp_apply, key]
  exact eq_zero_of_leibniz_of_apply_algebraMap_eq_zero Γ(X, X.basicOpen g)
    (Submonoid.powers g) e hmul hzero x

end Locality

/-! ### Uniqueness of the morphism attached to a derivation -/

section Uniqueness

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (N : T.Modules) {W : X.Opens}

/-- Two morphisms `a^* Ω_{X/S} ⟶ N` with the same derivation on `Γ(X, W)` have the same derivation
on the sections over every basic open of `W`. -/
theorem app_pullbackD_ext_basicOpen (hW : IsAffineOpen W) (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W)
    {φ ψ : pullbackCotangentSheaf f a ⟶ N}
    (h : ∀ b : Γ(X, W), φ.app ⊤ (pullbackD f a W hUW b) = ψ.app ⊤ (pullbackD f a W hUW b))
    (g : Γ(X, W)) (x : Γ(X, X.basicOpen g)) :
    φ.app (a ⁻¹ᵁ X.basicOpen g) (pullbackD f a (X.basicOpen g) (le_refl _) x)
      = ψ.app (a ⁻¹ᵁ X.basicOpen g) (pullbackD f a (X.basicOpen g) (le_refl _) x) := by
  refine sub_eq_zero.mp (eq_zero_of_leibniz_basicOpen a N hW g
    (fun y ↦ φ.app (a ⁻¹ᵁ X.basicOpen g) (pullbackD f a (X.basicOpen g) (le_refl _) y)
      - ψ.app (a ⁻¹ᵁ X.basicOpen g) (pullbackD f a (X.basicOpen g) (le_refl _) y))
    (fun y z ↦ ?_) (fun b ↦ ?_) x)
  · rw [app_pullbackD_mul, app_pullbackD_mul, smul_sub, smul_sub]
    abel
  · have h0 : N.presheaf.map (homOfLE hUW).op
          (φ.app (a ⁻¹ᵁ W) (pullbackD f a W (le_refl (a ⁻¹ᵁ W)) b))
        = N.presheaf.map (homOfLE hUW).op
          (ψ.app (a ⁻¹ᵁ W) (pullbackD f a W (le_refl (a ⁻¹ᵁ W)) b)) := by
      rw [← app_naturality φ hUW, ← app_naturality ψ hUW,
        map_pullbackD f a W (le_refl (a ⁻¹ᵁ W)) hUW hUW b]
      exact h b
    have hfac : ∀ z : Γ(N, a ⁻¹ᵁ W),
        N.presheaf.map (homOfLE ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le).op z
          = N.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ X.basicOpen g ≤ ⊤)).op
              (N.presheaf.map (homOfLE hUW).op z) := fun z ↦
      Functor.map_comp_apply N.presheaf _ _ z
    rw [pullbackD_map f a (X.basicOpen_le g) b,
      app_naturality φ ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le,
      app_naturality ψ ((Opens.map a.base).map (homOfLE (X.basicOpen_le g))).le,
      hfac, hfac, h0, sub_self]

/-- Let `W` be an affine open of `X` that contains the image of `a : T ⟶ X`. Two morphisms `a^*
Ω_{X/S} ⟶ N` with the same derivation `Γ(X, W) → Γ(T, N)` are equal. -/
theorem pullbackCotangentSheaf_hom_ext (hW : IsAffineOpen W) (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W)
    {φ ψ : pullbackCotangentSheaf f a ⟶ N}
    (h : ∀ b : Γ(X, W), φ.app ⊤ (pullbackD f a W hUW b) = ψ.app ⊤ (pullbackD f a W hUW b)) :
    φ = ψ := by
  have key : ∀ (V : X.Opens) (x : Γ(X, V)),
      φ.app (a ⁻¹ᵁ V) ((pullbackCotangentUnitApp f a V).hom (universalD f V x))
        = ψ.app (a ⁻¹ᵁ V) ((pullbackCotangentUnitApp f a V).hom (universalD f V x)) := by
    intro V x
    rw [← pullbackD_self]
    refine section_ext_of_restrict_basicOpen a N hW hUW V _ _ fun g hg ↦ ?_
    rw [← app_naturality φ ((Opens.map a.base).map (homOfLE hg)).le,
      ← app_naturality ψ ((Opens.map a.base).map (homOfLE hg)).le,
      ← pullbackD_map f a hg x]
    exact app_pullbackD_ext_basicOpen f a N hW hUW h g _
  refine (pullbackCotangentSheafHomEquiv f a N).injective (cotangentSheaf_hom_ext f ?_)
  ext U x
  change (pullbackCotangentSheafHomEquiv f a N φ).app U.unop (universalD f U.unop x)
      = (pullbackCotangentSheafHomEquiv f a N ψ).app U.unop (universalD f U.unop x)
  rw [pullbackCotangentSheafHomEquiv_app, pullbackCotangentSheafHomEquiv_app]
  exact key U.unop x

end Uniqueness

end DCAG.Smooth

end
