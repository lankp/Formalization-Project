/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/QuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# The morphism to the spectrum of global sections

## Main results

* `AlgebraicGeometry.isIso_toSpecΓ_restrict_basicOpen`: let `X` be a quasi-compact and
  quasi-separated scheme and `f` a global section whose basic open is affine. The morphism from `X`
  to the spectrum of its global sections is an isomorphism over `D(f)` ([Stacks, Tag 01P8]).
* `AlgebraicGeometry.isPullback_id_toSpecΓ_of_isOpenImmersion`: an open immersion of quasi-affine
  schemes is a base change of the morphism on spectra of global sections ([Stacks, Tag 0ARY]).

## References

* [Stacks Project, Tag 01P8](https://stacks.math.columbia.edu/tag/01P8)
* [Stacks Project, Tag 0ARY](https://stacks.math.columbia.edu/tag/0ARY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of affine schemes that is an isomorphism on global sections is an isomorphism. -/
lemma isIso_of_isAffine_of_isIso_appTop {A B : Scheme.{u}} [IsAffine A] [IsAffine B]
    (g : A ⟶ B) (hg : IsIso g.appTop) : IsIso g :=
  (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme.{u})
    (arrowIsoSpecΓOfIsAffine g)).mpr (inferInstanceAs (IsIso (Spec.map g.appTop)))

/-- Let `V` be an affine open with affine preimage. If `g` is an isomorphism on sections over `V`,
then it is an isomorphism over `V`. -/
private lemma isIso_morphismRestrict_of_isAffine {X Y : Scheme.{u}} (g : X ⟶ Y)
    (V : Y.Opens) [IsAffine V] (h₁ : IsAffine (g ⁻¹ᵁ V)) (h₂ : IsIso (g.app V)) :
    IsIso (g ∣_ V) := by
  have hV : V.ι ''ᵁ ⊤ = V := by simp
  refine isIso_of_isAffine_of_isIso_appTop (g ∣_ V) ?_
  rw [morphismRestrict_appTop]
  exact @IsIso.comp_isIso' _ _ _ _ _ _ _
    (Eq.mpr congr(IsIso (Scheme.Hom.app g $hV)) h₂)
    (inferInstanceAs
      (IsIso (X.presheaf.map (eqToHom (image_morphismRestrict_preimage g V ⊤)).op)))

/-- Let `X` be a quasi-compact and quasi-separated scheme and `f` a global section whose basic open
is affine. The morphism from `X` to the spectrum of its global sections is an isomorphism over
`D(f)` ([Stacks, Tag 01P8]). -/
@[stacks 01P8]
lemma isIso_toSpecΓ_restrict_basicOpen (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (f : Γ(X, ⊤)) (hf : IsAffineOpen (X.basicOpen f)) :
    IsIso (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen f) := by
  have : IsAffine (Scheme.Opens.toScheme (X := Spec Γ(X, ⊤)) (PrimeSpectrum.basicOpen f)) :=
    IsAffineOpen.Spec_basicOpen f
  exact isIso_morphismRestrict_of_isAffine X.toSpecΓ _
    (by simpa only [Scheme.toSpecΓ_preimage_basicOpen, IsAffineOpen] using hf)
    (isIso_ΓSpec_adjunction_unit_app_basicOpen f)

/-- Let `φ` be an isomorphism over `D`. An open immersion that is the composite of an isomorphism to
the preimage of `D` with `φ` has image `D`. -/
private lemma opensRange_eq_of_isIso_morphismRestrict {X Y Z : Scheme.{u}} (φ : Y ⟶ Z) (D : Z.Opens)
    [IsIso (φ ∣_ D)] {b : X ⟶ Z} [IsOpenImmersion b] (e : X ≅ (φ ⁻¹ᵁ D).toScheme)
    (he : e.hom ≫ (φ ⁻¹ᵁ D).ι ≫ φ = b) : b.opensRange = D := by
  rw [show b.opensRange = (e.hom ≫ (φ ∣_ D) ≫ D.ι).opensRange from
      TopologicalSpace.Opens.ext (congrArg (fun g : X ⟶ Z ↦ Set.range g)
        (by rw [morphismRestrict_ι, he])),
    Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Opens.opensRange_ι]

/-- An open immersion `f` maps the basic open of the pullback of a section `g` onto that of `g`, if
the latter lies in the image of `f`. -/
private lemma image_basicOpen_appTop_of_le_opensRange {U V : Scheme.{u}} (f : U ⟶ V)
    [IsOpenImmersion f] {g : Γ(V, ⊤)} (hg : V.basicOpen g ≤ f.opensRange) :
    f ''ᵁ U.basicOpen (f.appTop g) = V.basicOpen g := by
  rw [← Scheme.preimage_basicOpen_top, f.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hg]

/-- Let `f : U ⟶ V` be an open immersion to a quasi-affine scheme and `g` a global section of `V`
whose basic open is affine and lies in the image of `f`. The image of the basic open of the pullback
of `g` in the spectrum of the global sections of `V` is `D(g)`. -/
private lemma opensRange_basicOpen_ι_comp_toSpecΓ {U V : Scheme.{u}} (f : U ⟶ V) [IsOpenImmersion f]
    [V.IsQuasiAffine] {g : Γ(V, ⊤)} (hg : IsAffineOpen (V.basicOpen g))
    (hgr : V.basicOpen g ≤ f.opensRange) :
    ((U.basicOpen (f.appTop g)).ι ≫ f ≫ V.toSpecΓ).opensRange = PrimeSpectrum.basicOpen g := by
  have := isIso_toSpecΓ_restrict_basicOpen V g hg
  refine opensRange_eq_of_isIso_morphismRestrict V.toSpecΓ _
    (f.isoImage _ ≪≫ V.isoOfEq ((image_basicOpen_appTop_of_le_opensRange f hgr).trans
      (V.toSpecΓ_preimage_basicOpen g).symm)) ?_
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% Scheme.isoOfEq_hom_ι, reassoc_of% Scheme.Hom.isoImage_hom_ι]

/-- If `U` is quasi-affine and `D(a)` is affine, the morphism from `D(a)` to the spectrum of the
global sections of `U` has range `D(a)`. -/
private lemma opensRange_basicOpen_ι_toSpecΓ (U : Scheme.{u}) [U.IsQuasiAffine] (a : Γ(U, ⊤))
    (ha : IsAffineOpen (U.basicOpen a)) :
    ((U.basicOpen a).ι ≫ U.toSpecΓ).opensRange = PrimeSpectrum.basicOpen a := by
  have := isIso_toSpecΓ_restrict_basicOpen U a ha
  exact opensRange_eq_of_isIso_morphismRestrict U.toSpecΓ _
    (U.isoOfEq (U.toSpecΓ_preimage_basicOpen _).symm) 
    (by rw [← Category.assoc, Scheme.isoOfEq_hom_ι])

/-- For an open immersion `f : U ⟶ V` of quasi-affine schemes, `U` is covered by the preimages of
the affine opens `D(g)` of `V` that lie in the range of `f`. -/
private lemma iSup_basicOpen_appTop_eq_top {U V : Scheme.{u}} (f : U ⟶ V) [IsOpenImmersion f]
    [V.IsQuasiAffine] :
    ⨆ g : {g : Γ(V, ⊤) // IsAffineOpen (V.basicOpen g) ∧ V.basicOpen g ≤ f.opensRange},
      U.basicOpen (f.appTop g.1) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hxg, hgr⟩ :=
    (Scheme.IsQuasiAffine.isBasis_basicOpen V).exists_subset_of_mem_open
      (show f x ∈ f.opensRange by simp) f.opensRange.2
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg, hgr⟩, ?_⟩
  rwa [← Scheme.preimage_basicOpen_top]

/-- An open immersion `U ⟶ V` of quasi-affine schemes is the base change of the morphism on spectra
of global sections along the morphism from `V` to the spectrum of its global sections ([Stacks, Tag
0ARY]). -/
@[stacks 0ARY]
lemma isPullback_id_toSpecΓ_of_isOpenImmersion (U V : Scheme.{u}) (f : U ⟶ V)
    [IsOpenImmersion f]
    [U.IsQuasiAffine] [V.IsQuasiAffine] :
    IsPullback (𝟙 U) U.toSpecΓ (f ≫ V.toSpecΓ) (Spec.map f.appTop) := by
  let 𝒰 : U.OpenCover := U.openCoverOfIsOpenCover _ (iSup_basicOpen_appTop_eq_top f)
  refine Scheme.isPullback_of_openCover (𝟙 U) U.toSpecΓ (f ≫ V.toSpecΓ) (Spec.map f.appTop) 𝒰
    fun i ↦ ?_
  have hU : IsAffineOpen (U.basicOpen (f.appTop i.1)) :=
    (IsAffine.iff_of_isIso (f.isoImage _ ≪≫
      V.isoOfEq (image_basicOpen_appTop_of_le_opensRange f i.2.2)).hom).2 i.2.1
  have : IsAffine (U.basicOpen (f.appTop i.1)) := hU
  have := isIso_toSpecΓ_restrict_basicOpen U (f.appTop i.1) hU
  have hfactor : (𝒰.pullback₁ (𝟙 U)).f i = 𝒰.pullbackHom (𝟙 U) i ≫ 𝒰.f i :=
    (Category.comp_id _).symm.trans pullback.condition
  have : IsIso (𝒰.pullbackHom (𝟙 U) i) := pullback_snd_iso_of_left_iso (f := 𝟙 U) (g := 𝒰.f i)
  have : IsOpenImmersion ((𝒰.pullback₁ (𝟙 U)).f i ≫ U.toSpecΓ) := by
    rw [hfactor]
    infer_instance
  apply IsOpenImmersion.isPullback
  · simp only [Category.assoc, ← Scheme.toSpecΓ_naturality, hfactor]
  · change Spec.map f.appTop ⁻¹ᵁ
      ((U.basicOpen (f.appTop i.1)).ι ≫ f ≫ V.toSpecΓ).opensRange = _
    rw [opensRange_basicOpen_ι_comp_toSpecΓ f i.2.1 i.2.2, SpecMap_preimage_basicOpen]
    simp only [hfactor, Category.assoc, Scheme.Hom.opensRange_comp_of_isIso]
    exact (opensRange_basicOpen_ι_toSpecΓ U _ hU).symm

end AlgebraicGeometry
