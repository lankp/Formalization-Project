/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/IndQuasiAffine/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability

/-!
# Characterizations of ind-quasi-affine morphisms

A morphism `f : X ⟶ Y` is ind-quasi-affine if and only if every quasi-compact open subscheme `U` of
`f ⁻¹ᵁ V` is quasi-affine over `V`, for all affine opens `V` of `Y`, for all quasi-compact and
quasi-separated opens, or for the members of one covering by such opens.

## Main results

* `AlgebraicGeometry.isIndQuasiAffineHom_tfae`: the equivalence of these conditions.
* `AlgebraicGeometry.IsIndQuasiAffine.of_iso`: invariance under isomorphisms of schemes.
* `AlgebraicGeometry.isIndQuasiAffineHom_of_isIndQuasiAffine_source`: a morphism with
  ind-quasi-affine source is ind-quasi-affine.
* `AlgebraicGeometry.isIndQuasiAffineHom_respectsIso`: invariance under isomorphisms of the source
  and of the target.
* `AlgebraicGeometry.isIndQuasiAffineHom_isZariskiLocalAtTarget`: being ind-quasi-affine is Zariski
  local on the target.

## References

* [Stacks Project, Tag 0F1U](https://stacks.math.columbia.edu/tag/0F1U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme isomorphic to an ind-quasi-affine scheme is ind-quasi-affine. -/
lemma IsIndQuasiAffine.of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [IsIndQuasiAffine X] :
    IsIndQuasiAffine Y := by
  refine ⟨fun U hU ↦ ?_⟩
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have hc : CompactSpace (e.hom ⁻¹ᵁ U).toScheme :=
    (TopCat.homeoOfIso (asIso (e.hom.preimageIso U).inv.base)).compactSpace
  have : (e.hom ⁻¹ᵁ U).toScheme.IsQuasiAffine :=
    IsIndQuasiAffine.isQuasiAffine _ (isCompact_iff_compactSpace.mpr hc)
  exact Scheme.IsQuasiAffine.of_isAffineHom ((e.hom.preimageIso U).symm).hom

/-- A morphism with ind-quasi-affine source is ind-quasi-affine. -/
lemma isIndQuasiAffineHom_of_isIndQuasiAffine_source {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIndQuasiAffine X] : IsIndQuasiAffineHom f := by
  refine ⟨fun U _ ↦ ⟨fun W hW ↦ ?_⟩⟩
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  have hO : IsCompact (((f ⁻¹ᵁ U).ι ''ᵁ W : X.Opens) : Set X) :=
    hW.image (f ⁻¹ᵁ U).ι.continuous
  have : ((f ⁻¹ᵁ U).ι ''ᵁ W).toScheme.IsQuasiAffine := IsIndQuasiAffine.isQuasiAffine _ hO
  exact Scheme.IsQuasiAffine.of_isAffineHom ((f ⁻¹ᵁ U).ι.isoImage W).hom

/-- Being ind-quasi-affine is invariant under isomorphisms of the source and of the target. -/
instance isIndQuasiAffineHom_respectsIso :
    MorphismProperty.RespectsIso (@IsIndQuasiAffineHom : MorphismProperty Scheme.{u}) := by
  apply MorphismProperty.RespectsIso.mk
  · intro X Y Z e f hf
    refine ⟨fun V hV ↦ ?_⟩
    have : IsIndQuasiAffine (f ⁻¹ᵁ V).toScheme := hf.isIndQuasiAffine_preimage V hV
    rw [Scheme.Hom.comp_preimage]
    exact IsIndQuasiAffine.of_iso (e.hom.preimageIso (f ⁻¹ᵁ V)).symm
  · intro X Y Z e f hf
    refine ⟨fun V hV ↦ ?_⟩
    rw [Scheme.Hom.comp_preimage]
    exact hf.isIndQuasiAffine_preimage _ (hV.preimage_of_isIso e.hom)

/-- If `f ⁻¹ᵁ V` is ind-quasi-affine and `V` is quasi-separated, then every quasi-compact open of
`f ⁻¹ᵁ V` is quasi-affine over `V`. -/
private lemma isQuasiAffineHom_comp_restrict_of_isIndQuasiAffine {X Y : Scheme.{u}} {f : X ⟶ Y}
    {V : Y.Opens} [IsIndQuasiAffine (f ⁻¹ᵁ V).toScheme] (hV : IsQuasiSeparated (V : Set Y))
    (U : (f ⁻¹ᵁ V).toScheme.Opens) (hU : IsCompact (U : Set (f ⁻¹ᵁ V).toScheme)) :
    IsQuasiAffineHom (U.ι ≫ f ∣_ V) := by
  have : U.toScheme.IsQuasiAffine := IsIndQuasiAffine.isQuasiAffine U hU
  have : QuasiSeparatedSpace V.toScheme :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ V.isOpen).mp hV
  exact isQuasiAffineHom_of_isQuasiAffine_of_quasiSeparatedSpace (U.ι ≫ f ∣_ V)

/-- Suppose that every quasi-compact open of `f ⁻¹ᵁ V` is quasi-affine over `V`.  Then a
quasi-compact open of `X` that lies over an affine open `W ≤ V` is quasi-affine. -/
private lemma isQuasiAffine_of_le_preimage {X Y : Scheme.{u}} {f : X ⟶ Y} {V W : Y.Opens}
    (hf : ∀ U : (f ⁻¹ᵁ V).toScheme.Opens, IsCompact (U : Set (f ⁻¹ᵁ V).toScheme) →
      IsQuasiAffineHom (U.ι ≫ f ∣_ V))
    (hW : IsAffineOpen W) (hWV : W ≤ V) {K : X.Opens} (hK : IsCompact (K : Set X))
    (hKW : K ≤ f ⁻¹ᵁ W) : K.toScheme.IsQuasiAffine := by
  have hKV : K ≤ f ⁻¹ᵁ V := hKW.trans (f.preimage_mono hWV)
  let U : (f ⁻¹ᵁ V).toScheme.Opens := (f ⁻¹ᵁ V).ι ⁻¹ᵁ K
  let e : K.toScheme ≅ U.toScheme := (Scheme.Opens.isoOfLE hKV).symm
  have : CompactSpace K.toScheme := isCompact_iff_compactSpace.mp hK
  have hU : CompactSpace U.toScheme := (TopCat.homeoOfIso (asIso e.hom.base)).compactSpace
  have : IsQuasiAffineHom (U.ι ≫ f ∣_ V) := hf U (isCompact_iff_compactSpace.mpr hU)
  have hWV' : IsAffineOpen (V.ι ⁻¹ᵁ W) := hW.preimage_of_isOpenImmersion V.ι
    (by simpa [Scheme.Opens.opensRange_ι] using hWV)
  have hpre : (U.ι ≫ f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W) = ⊤ := by
    refine top_le_iff.mp fun y _ ↦ ?_
    change ((U.ι ≫ f ∣_ V) ≫ V.ι) y ∈ W
    rw [Category.assoc, morphismRestrict_ι f V, ← Category.assoc]
    exact hKW y.property
  have : (⊤ : U.toScheme.Opens).toScheme.IsQuasiAffine := by
    rw [← hpre]
    exact IsQuasiAffineHom.isQuasiAffine_preimage _ hWV'
  have : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isAffineHom U.toScheme.topIso.symm.hom
  exact Scheme.IsQuasiAffine.of_isAffineHom e.hom

/-- Suppose that `Y` is covered by opens `W j` such that the quasi-compact opens of `f ⁻¹ᵁ W j` are
quasi-affine over `W j`.  Then a quasi-compact open of `f ⁻¹ᵁ V` is quasi-affine over `V`, for each
quasi-separated open `V`. -/
private lemma isQuasiAffineHom_of_iSup_eq_top {X Y : Scheme.{u}} {f : X ⟶ Y} {ι : Type u}
    {W : ι → Y.Opens} (hW : iSup W = ⊤)
    (hf : ∀ j (U : (f ⁻¹ᵁ W j).toScheme.Opens), IsCompact (U : Set (f ⁻¹ᵁ W j).toScheme) →
      IsQuasiAffineHom (U.ι ≫ f ∣_ W j))
    {V : Y.Opens} (hV : IsQuasiSeparated (V : Set Y)) (U : (f ⁻¹ᵁ V).toScheme.Opens)
    (hU : IsCompact (U : Set (f ⁻¹ᵁ V).toScheme)) : IsQuasiAffineHom (U.ι ≫ f ∣_ V) := by
  have hx (x : V.toScheme) : ∃ (j : ι) (A : V.toScheme.Opens), IsAffineOpen A ∧ x ∈ A ∧
      A ≤ V.ι ⁻¹ᵁ W j := by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hW ▸ trivial : V.ι x ∈ iSup W)
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAW⟩ :=
      V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hj (V.ι ⁻¹ᵁ W j).isOpen
    exact ⟨j, A, hA, hxA, hAW⟩
  choose j A hA hxA hAW using hx
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace V.toScheme :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ V.isOpen).mp hV
  have hqc : QuasiCompact (U.ι ≫ f ∣_ V) := quasiCompact_of_compactSpace _
  refine (isQuasiAffineHom_iff_of_iSup_eq_top (U.ι ≫ f ∣_ V) A hA
    (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxA x⟩)).2 fun x ↦ ?_
  let K : X.Opens := (f ⁻¹ᵁ V).ι ''ᵁ (U.ι ''ᵁ ((U.ι ≫ f ∣_ V) ⁻¹ᵁ A x))
  have hK : IsCompact (K : Set X) :=
    ((quasiCompact_iff_forall_isAffineOpen.mp hqc (A x) (hA x)).image U.ι.continuous).image
      (f ⁻¹ᵁ V).ι.continuous
  have hKA : K ≤ f ⁻¹ᵁ (V.ι ''ᵁ A x) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(f ∣_ V) (U.ι t), ht, congrArg (fun k : (f ⁻¹ᵁ V).toScheme ⟶ Y ↦ k (U.ι t))
      (morphismRestrict_ι f V)⟩
  have : K.toScheme.IsQuasiAffine := isQuasiAffine_of_le_preimage (hf (j x))
    ((hA x).image_of_isOpenImmersion V.ι) (by rintro _ ⟨z, hz, rfl⟩; exact hAW x hz) hK hKA
  exact Scheme.IsQuasiAffine.of_isAffineHom (U.ι.isoImage _ ≪≫ (f ⁻¹ᵁ V).ι.isoImage _).hom

/-- The following are equivalent for `f : X ⟶ Y`: `f` is ind-quasi-affine; the quasi-compact opens
of `f ⁻¹ᵁ V` are quasi-affine over `V` for all affine opens `V`; the same for the members of a
covering of `Y` by quasi-compact and quasi-separated opens; the same for all quasi-compact and
quasi-separated opens `V`. -/
@[stacks 0F1U "equivalent characterizations"]
theorem isIndQuasiAffineHom_tfae {X Y : Scheme.{u}} (f : X ⟶ Y) :
    List.TFAE [
      IsIndQuasiAffineHom f,
      ∀ (V : Y.Opens), IsAffineOpen V →
        ∀ (U : (f ⁻¹ᵁ V).toScheme.Opens), IsCompact (U : Set (f ⁻¹ᵁ V).toScheme) →
          IsQuasiAffineHom (U.ι ≫ f ∣_ V),
      ∃ (ι : Type u) (V : ι → Y.Opens),
        (iSup V = ⊤) ∧
          (∀ j, IsCompact (V j : Set Y)) ∧
          (∀ j, IsQuasiSeparated (V j : Set Y)) ∧
          (∀ j (U : (f ⁻¹ᵁ V j).toScheme.Opens),
              IsCompact (U : Set (f ⁻¹ᵁ V j).toScheme) →
                IsQuasiAffineHom (U.ι ≫ f ∣_ (V j))),
      ∀ (V : Y.Opens), IsCompact (V : Set Y) → IsQuasiSeparated (V : Set Y) →
        ∀ (U : (f ⁻¹ᵁ V).toScheme.Opens), IsCompact (U : Set (f ⁻¹ᵁ V).toScheme) →
          IsQuasiAffineHom (U.ι ≫ f ∣_ V)] := by
  tfae_have 1 → 2 := fun hf V hV U hU ↦
    have := hf.isIndQuasiAffine_preimage V hV
    isQuasiAffineHom_comp_restrict_of_isIndQuasiAffine hV.isQuasiSeparated U hU
  tfae_have 2 → 1 := fun h ↦ ⟨fun V hV ↦ ⟨fun U hU ↦
    have : IsQuasiAffineHom (U.ι ≫ f ∣_ V) := h V hV U hU
    have : IsAffine V.toScheme := hV
    Scheme.IsQuasiAffine.of_isQuasiAffineHom (U.ι ≫ f ∣_ V)⟩⟩
  tfae_have 2 → 3 := fun h ↦
    ⟨Y.affineOpens, fun W ↦ (W : Y.Opens), iSup_affineOpens_eq_top Y,
      fun W ↦ W.2.isCompact, fun W ↦ W.2.isQuasiSeparated, fun W ↦ h _ W.2⟩
  tfae_have 4 → 2 := fun h V hV U hU ↦ h V hV.isCompact hV.isQuasiSeparated U hU
  tfae_have 3 → 4 := fun ⟨_, _, hcover, _, _, hall⟩ _ _ hV U hU ↦
    isQuasiAffineHom_of_iSup_eq_top hcover hall hV U hU
  tfae_finish

/-- The restriction of an ind-quasi-affine morphism to an open of the target is ind-quasi-affine. -/
private lemma isIndQuasiAffineHom_restrict {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsIndQuasiAffineHom f) (V : Y.Opens) : IsIndQuasiAffineHom (f ∣_ V) := by
  refine ⟨fun W hW ↦ ?_⟩
  have : IsIndQuasiAffine (f ⁻¹ᵁ (V.ι ''ᵁ W)).toScheme :=
    hf.isIndQuasiAffine_preimage _ (hW.image_of_isOpenImmersion V.ι)
  exact IsIndQuasiAffine.of_iso (((f ⁻¹ᵁ V).ι.isoImage ((f ∣_ V) ⁻¹ᵁ W) ≪≫
    X.isoOfEq (image_morphismRestrict_preimage f V W)).symm)

/-- If `f ∣_ V` is ind-quasi-affine, then so is the inverse image of each affine open contained in
`V`. -/
private lemma isIndQuasiAffine_preimage_of_le {X Y : Scheme.{u}} {f : X ⟶ Y} {V W : Y.Opens}
    (hf : IsIndQuasiAffineHom (f ∣_ V)) (hWV : W ≤ V) (hW : IsAffineOpen W) :
    IsIndQuasiAffine (f ⁻¹ᵁ W).toScheme := by
  have himg : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 hWV]
  have : IsIndQuasiAffine ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W)).toScheme :=
    hf.isIndQuasiAffine_preimage _ (hW.preimage_of_isOpenImmersion V.ι
      (by simpa [Scheme.Opens.opensRange_ι] using hWV))
  refine IsIndQuasiAffine.of_iso ((f ⁻¹ᵁ V).ι.isoImage ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W)) ≪≫
    X.isoOfEq ?_)
  rw [image_morphismRestrict_preimage f V (V.ι ⁻¹ᵁ W), himg]

/-- A morphism is ind-quasi-affine if it is so over the members of an open covering of the target.
-/
private lemma isIndQuasiAffineHom_of_iSup_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
    (V : ι → Y.Opens) (hV : iSup V = ⊤) (hf : ∀ i, IsIndQuasiAffineHom (f ∣_ V i)) :
    IsIndQuasiAffineHom f := by
  have h3 : ∃ (κ : Type u) (W : κ → Y.Opens),
      (iSup W = ⊤) ∧
        (∀ j, IsCompact (W j : Set Y)) ∧
        (∀ j, IsQuasiSeparated (W j : Set Y)) ∧
        (∀ j (U : (f ⁻¹ᵁ W j).toScheme.Opens),
            IsCompact (U : Set (f ⁻¹ᵁ W j).toScheme) →
              IsQuasiAffineHom (U.ι ≫ f ∣_ (W j))) := by
    refine ⟨{p : ι × Y.Opens // IsAffineOpen p.2 ∧ p.2 ≤ V p.1}, fun p ↦ p.1.2, ?_,
      fun p ↦ p.2.1.isCompact, fun p ↦ p.2.1.isQuasiSeparated, ?_⟩
    · refine top_le_iff.mp fun y _ ↦ Opens.mem_iSup.mpr ?_
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show y ∈ (⨆ i, V i : Y.Opens) by rw [hV]; trivial)
      obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hyW₀, hW₀V⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hi (V i).isOpen
      exact ⟨⟨(i, W₀), hW₀, hW₀V⟩, hyW₀⟩
    · intro p U hU
      have : IsIndQuasiAffine (f ⁻¹ᵁ p.1.2).toScheme :=
        isIndQuasiAffine_preimage_of_le (hf p.1.1) p.2.2 p.2.1
      exact isQuasiAffineHom_comp_restrict_of_isIndQuasiAffine p.2.1.isQuasiSeparated U hU
  exact ((isIndQuasiAffineHom_tfae f).out 3 1).mp h3

/-- Being ind-quasi-affine is Zariski local on the target. -/
@[stacks 0F1U "Zariski locality on the base"]
instance isIndQuasiAffineHom_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsIndQuasiAffineHom : MorphismProperty Scheme.{u}) :=
  IsZariskiLocalAtTarget.mk' (P := @IsIndQuasiAffineHom)
    (fun _ V hf ↦ isIndQuasiAffineHom_restrict hf V) isIndQuasiAffineHom_of_iSup_eq_top

end AlgebraicGeometry
