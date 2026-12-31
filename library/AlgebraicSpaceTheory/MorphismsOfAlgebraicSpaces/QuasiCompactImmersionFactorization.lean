/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactImmersionFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcOpenImmersion
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-compact immersions of algebraic spaces

A quasi-compact immersion of algebraic spaces is an open immersion into its scheme-theoretic image.
Therefore it is an open immersion followed by a closed immersion. For schemes this is Stacks 01RG.

## References

* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 07TW](https://stacks.math.columbia.edu/tag/07TW)
* [Stacks Project, Tag 081I](https://stacks.math.columbia.edu/tag/081I)
* [Stacks Project, Tag 081U](https://stacks.math.columbia.edu/tag/081U)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The pullback, as a subobject, of the closed subscheme of an ideal sheaf is the closed subscheme
of the inverse image of that ideal sheaf ([EGA, I 4.4.1]). -/
private theorem Scheme.IdealSheafData.pullback_obj_mk_subschemeι {X Y : Scheme.{u}}
    (I : Y.IdealSheafData) (g : X ⟶ Y) :
    (Subobject.pullback g).obj (Subobject.mk I.subschemeι) =
      Subobject.mk (I.comap g).subschemeι := by
  have hfac : (I.comapIso g).hom ≫ (pullbackSymmetry g I.subschemeι).hom ≫
      pullback.snd I.subschemeι g = (I.comap g).subschemeι := by
    rw [pullbackSymmetry_hom_comp_snd]
    exact Scheme.IdealSheafData.comapIso_hom_fst I g
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback I.subschemeι g)]
  refine Subobject.mk_eq_mk_of_comm _ _
    (I.comapIso g ≪≫ pullbackSymmetry g I.subschemeι).symm ?_
  rw [← hfac]
  simp

/-- A morphism which factors through a monomorphism factors through the subobject that the
monomorphism determines. -/
private theorem mk_factors_of_eq_comp {W Y Z : Scheme.{u}} (i : Z ⟶ Y) [Mono i] {k : W ⟶ Y}
    {l : W ⟶ Z} (h : l ≫ i = k) : (Subobject.mk i).Factors k :=
  h ▸ Subobject.factors_of_factors_right l (Subobject.mk_factors_self i)

/-- A monomorphism is an isomorphism if the identity factors through its subobject. -/
private theorem isIso_of_mk_factors_id {Y Z : Scheme.{u}} (i : Z ⟶ Y) [Mono i]
    (h : (Subobject.mk i).Factors (𝟙 Y)) : IsIso i := by
  obtain ⟨g, hg⟩ : ∃ g : Y ⟶ Z, g ≫ i = 𝟙 Y := (Subobject.mk_factors_iff i (𝟙 Y)).mp h
  refine ⟨⟨g, ?_, hg⟩⟩
  exact (cancel_mono i).mp (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp])

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Invariance of the scheme-theoretic image of a chart base change -/

section Invariance

variable {X G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f` be a quasi-compact representable morphism to `X`, let `p : U ⟶ X` be a chart and `r : R
⟶ U` a flat morphism. The scheme-theoretic image of the base change of `f` along `p` pulls back
along `r` to the scheme-theoretic image of the base change of `f` along `r ≫ p` ([EGA, IV 2.3.2]).
-/
private theorem pullback_obj_mk_imageι_snd {f : G ⟶ X}
    (hf : yoneda.relativelyRepresentable f) {U R : BigFppfOver B S hS}
    (p : yoneda.obj U ⟶ X) (r : R ⟶ U) (ψ : yoneda.obj R ⟶ X)
    (hψ : yoneda.map r ≫ p = ψ)
    (hflat : Flat ((BigFppfOver.toScheme B S hS).map r))
    (hqc : _root_.AlgebraicGeometry.QuasiCompact
      ((BigFppfOver.toScheme B S hS).map (hf.snd p))) :
    (Subobject.pullback ((BigFppfOver.toScheme B S hS).map r)).obj
        (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hf.snd p)).imageι) =
      Subobject.mk ((BigFppfOver.toScheme B S hS).map (hf.snd ψ)).imageι := by
  have _hflat := hflat
  have _hqc := hqc
  obtain ⟨l, hsq⟩ := exists_isPullback_snd_comp B S hS hf p r ψ hψ
  have hcan : IsPullback
      (pullback.fst ((BigFppfOver.toScheme B S hS).map (hf.snd p))
        ((BigFppfOver.toScheme B S hS).map r))
      (pullback.snd ((BigFppfOver.toScheme B S hS).map (hf.snd p))
        ((BigFppfOver.toScheme B S hS).map r))
      ((BigFppfOver.toScheme B S hS).map (hf.snd p))
      ((BigFppfOver.toScheme B S hS).map r) :=
    IsPullback.of_hasPullback _ _
  have hcomp : (hsq.isoIsPullback _ _ hcan).hom ≫
      pullback.snd ((BigFppfOver.toScheme B S hS).map (hf.snd p))
        ((BigFppfOver.toScheme B S hS).map r) =
      (BigFppfOver.toScheme B S hS).map (hf.snd ψ) :=
    hsq.isoIsPullback_hom_snd _ _ hcan
  have hker : ((BigFppfOver.toScheme B S hS).map (hf.snd ψ)).ker =
      ((BigFppfOver.toScheme B S hS).map (hf.snd p)).ker.comap
        ((BigFppfOver.toScheme B S hS).map r) := by
    rw [← hcomp, Scheme.Hom.ker_comp_of_isIso]
    exact ker_pullback_snd_eq_comap ((BigFppfOver.toScheme B S hS).map r)
      ((BigFppfOver.toScheme B S hS).map (hf.snd p))
  rw [Scheme.IdealSheafData.pullback_obj_mk_subschemeι, ← hker]

/-- Let `U ⟶ X` be a surjective étale chart and let `f` be a quasi-compact representable morphism to
`X`. The scheme-theoretic image in `U` of the base change of `f` is invariant under the relation of
the chart. -/
private theorem isInvariantSubscheme_mk_imageι {U : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    {f : G ⟶ X} (hf : yoneda.relativelyRepresentable f)
    (hqc : _root_.AlgebraicGeometry.QuasiCompact
      ((BigFppfOver.toScheme B S hS).map (hf.snd φ))) :
    IsInvariantSubscheme B S hS hs
      (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hf.snd φ)).imageι) := by
  have _ := etale_atlasRelationTarget B S hS hs he
  have _ := etale_atlasRelationSource B S hS hs he
  exact (pullback_obj_mk_imageι_snd B S hS hf φ (atlasRelationTarget B S hS hs) _ rfl
      inferInstance hqc).trans
    (pullback_obj_mk_imageι_snd B S hS hf φ (atlasRelationSource B S hS hs) _
      (yoneda_map_atlasRelationSource_comp B S hS hs) inferInstance hqc).symm

end Invariance

/-! ### Open immersions onto a full scheme-theoretic image -/

section Criterion

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A representable morphism `f` to `X` factors through the subspace of `X` that the
scheme-theoretic image of its base change to a chart cuts out. -/
private theorem range_le_invariantSubspace_mk_imageι {U : BigFppfOver B S hS}
    (φ : yoneda.obj U ⟶ X) {f : Z ⟶ X} (hf : yoneda.relativelyRepresentable f) :
    Subfunctor.range f ≤ invariantSubspace B S hS φ
      (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hf.snd φ)).imageι) := by
  rintro T x ⟨z, rfl⟩ T' g f' hcomm
  have hnat : f.app (Opposite.op T') (Z.map g.op z) = X.map g.op (f.app T z) :=
    NatTrans.naturality_apply f g.op z
  have hw : yonedaEquiv.symm (Z.map g.op z) ≫ f = yoneda.map f' ≫ φ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
      Equiv.apply_symm_apply, hnat, ← hcomm]
  refine (mem_subschemePoints_iff B S hS f').2 (mk_factors_of_eq_comp _
    (l := (BigFppfOver.toScheme B S hS).map (hf.lift (yonedaEquiv.symm (Z.map g.op z)) f' hw) ≫
      ((BigFppfOver.toScheme B S hS).map (hf.snd φ)).toImage) ?_)
  rw [Category.assoc, Scheme.Hom.toImage_imageι, ← CategoryTheory.Functor.map_comp,
    hf.lift_snd]

/-- An invariant closed subscheme of a chart of `X` is the whole chart if it cuts out the whole
of `X`. -/
private theorem isIso_of_invariantSubspace_mk_eq_top {U : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)
    {Y : Scheme.{u}} (i : Y ⟶ (BigFppfOver.toScheme B S hS).obj U) [Mono i]
    (hinv : IsInvariantSubscheme B S hS hs (Subobject.mk i))
    (htop : invariantSubspace B S hS φ (Subobject.mk i) = ⊤) : IsIso i := by
  have hsp : subschemePoints B S hS (Subobject.mk i) = ⊤ := by
    rw [← preimage_invariantSubspace B S hS hs _ hinv, htop]
    exact le_antisymm le_top fun _ _ _ ↦ trivial
  have hmem := (mem_subschemePoints_iff B S hS (𝟙 U)).1
    (by rw [hsp]; trivial :
      𝟙 U ∈ (subschemePoints B S hS (Subobject.mk i)).obj (Opposite.op U))
  rw [CategoryTheory.Functor.map_id] at hmem
  exact isIso_of_mk_factors_id _ hmem

/-- A quasi-compact immersion of algebraic spaces is an open immersion if its scheme-theoretic
image is the whole target. -/
theorem isOpenImmersion_of_schemeTheoreticImageSubfunctor_eq_top
    (hX : IsAlgebraicSpace B S hS X) (f : Z ⟶ X) (hf : IsImmersion B S hS f)
    (hq : IsQuasiCompact B S hS f)
    (hfull : schemeTheoreticImageSubfunctor B S hS f = ⊤) :
    IsOpenImmersion B S hS f := by
  obtain ⟨U, φ, hs, he⟩ := hX.exists_atlas
  have hrep : yoneda.relativelyRepresentable f := hf.rep
  let m := (BigFppfOver.toScheme B S hS).map (hrep.snd φ)
  have : _root_.AlgebraicGeometry.IsImmersion m := hf.property_snd φ
  have hqc : _root_.AlgebraicGeometry.QuasiCompact m :=
    (presheaf_quasiCompact_of_isQuasiCompact B S hS hrep hq).property_snd φ
  have hci : _root_.AlgebraicGeometry.IsClosedImmersion (Subobject.mk m.imageι).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk m.imageι]
    infer_instance
  have hinv := isInvariantSubscheme_mk_imageι B S hS hs he hrep hqc
  have hW := isAlgebraicSpace_and_presheaf_invariantSubspace B S hS hs he
    (isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS) hX _ inferInstance hci hinv
  have hiso : IsIso m.imageι := isIso_of_invariantSubspace_mk_eq_top B S hS hs _ hinv
    (top_unique (hfull ▸ schemeTheoreticImageSubfunctor_le B S hS f hW
      (range_le_invariantSubspace_mk_imageι B S hS φ hrep)))
  have hopen : _root_.AlgebraicGeometry.IsOpenImmersion m := by
    rw [← Scheme.Hom.toImage_imageι m]
    exact MorphismProperty.comp_mem (@_root_.AlgebraicGeometry.IsOpenImmersion.{u}) _ _
      (isOpenImmersion_toImage _ (Or.inl hqc)) inferInstance
  have : MorphismProperty.IsLocalAtTarget
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u}) Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  exact (presheaf_inverseImage_iff_atlas_snd B S hS
    (@_root_.AlgebraicGeometry.IsOpenImmersion.{u}) f hrep U φ hs he).2 hopen

end Criterion

/-! ### The scheme-theoretic image of the morphism onto the scheme-theoretic image -/

section Full

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism that factors through a subfunctor `W` is its own base change along the inclusion of
`W`. -/
theorem isPullback_lift (f : Z ⟶ X) {W : Subfunctor X}
    (hfW : Subfunctor.range f ≤ W) :
    IsPullback (𝟙 Z) (Subfunctor.lift f hfW) f W.ι := by
  have hfac : Subfunctor.lift f hfW ≫ W.ι = f := Subfunctor.lift_ι _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (fst := 𝟙 Z) (snd := Subfunctor.lift f hfW) (eq := by rw [Category.id_comp, hfac])
    (fun s ↦ s.fst) (fun s ↦ by rw [Category.comp_id]) (fun s ↦ ?_) (fun s m hm _ ↦ ?_))
  · refine (cancel_mono W.ι).1 ?_
    rw [Category.assoc, hfac]
    exact s.condition
  · rw [← Category.comp_id m, hm]

/-- The range of the inclusion of a closed subspace of a closed subspace is a closed
subspace. -/
private theorem isClosedSubspace_range_ι_comp_ι {C : Subfunctor X}
    (hC : IsClosedSubspace B S hS C) {D : Subfunctor C.toFunctor}
    (hD : IsClosedSubspace B S hS D) :
    IsClosedSubspace B S hS (Subfunctor.range (D.ι ≫ C.ι)) := by
  have hfac : (asIso (Subfunctor.toRange (D.ι ≫ C.ι))).hom ≫
      (Subfunctor.range (D.ι ≫ C.ι)).ι = D.ι ≫ C.ι := Subfunctor.toRange_ι _
  refine ⟨isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange (D.ι ≫ C.ι))) hD.1, ?_⟩
  refine (MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
    (asIso (Subfunctor.toRange (D.ι ≫ C.ι))).hom (Subfunctor.range (D.ι ≫ C.ι)).ι).1 ?_
  rw [hfac]
  exact isClosedImmersion_comp B S hS _ _ hD.2 hC.2

/-- Let `C` be the smallest closed subspace through which `f` factors. A closed subspace of `C`
through which `f` factors is all of `C`. -/
private theorem eq_top_of_isClosedSubspace_of_range_le (f : Z ⟶ X) {C : Subfunctor X}
    (hC : IsClosedSubspace B S hS C)
    (hCmin : ∀ W : Subfunctor X, IsClosedSubspace B S hS W → Subfunctor.range f ≤ W → C ≤ W)
    {g : Z ⟶ C.toFunctor} (hg : g ≫ C.ι = f) {D : Subfunctor C.toFunctor}
    (hD : IsClosedSubspace B S hS D) (hgD : Subfunctor.range g ≤ D) : D = ⊤ := by
  have hle : C ≤ Subfunctor.range (D.ι ≫ C.ι) := by
    refine hCmin _ (isClosedSubspace_range_ι_comp_ι B S hS hC hD) ?_
    rw [← hg, ← Subfunctor.lift_ι g hgD, Category.assoc]
    exact Subfunctor.range_comp_le _ _
  refine le_antisymm le_top fun T x _ ↦ ?_
  obtain ⟨y, hy⟩ := hle T x.2
  have hxy : D.ι.app T y = x := Subtype.ext hy
  rw [← hxy]
  exact y.2

/-- The scheme-theoretic image of the morphism `Z ⟶ W` to the scheme-theoretic image `W` of `f` is
`W`. -/
theorem schemeTheoreticImageSubfunctor_toSchemeTheoreticImage_eq_top (f : Z ⟶ X)
    (hX : IsAlgebraicSpace B S hS X) :
    schemeTheoreticImageSubfunctor B S hS (toSchemeTheoreticImage B S hS f) = ⊤ :=
  eq_top_of_isClosedSubspace_of_range_le B S hS f
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hX)
    (fun _ hW hfW ↦ schemeTheoreticImageSubfunctor_le B S hS f hW hfW)
    (toSchemeTheoreticImage_ι B S hS f)
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (toSchemeTheoreticImage B S hS f)
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hX).1)
    (range_le_schemeTheoreticImageSubfunctor B S hS (toSchemeTheoreticImage B S hS f))

end Full

/-! ### The factorization -/

section Factorization

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A quasi-compact immersion of algebraic spaces is an open immersion into its scheme-theoretic
image. -/
@[ega "I 9.5.10" "open immersion"]
theorem isOpenImmersion_toSchemeTheoreticImage (hX : IsAlgebraicSpace B S hS X) (f : Z ⟶ X)
    (hf : IsImmersion B S hS f) (hq : IsQuasiCompact B S hS f) :
    IsOpenImmersion B S hS (toSchemeTheoreticImage B S hS f) := by
  have hCclosed : IsClosedSubspace B S hS (schemeTheoreticImageSubfunctor B S hS f) :=
    isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hX
  have hsq : IsPullback (𝟙 Z) (toSchemeTheoreticImage B S hS f) f
      (schemeTheoreticImageSubfunctor B S hS f).ι :=
    isPullback_lift B S hS f (range_le_schemeTheoreticImageSubfunctor B S hS f)
  have _hsbc : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact isOpenImmersion_of_schemeTheoreticImageSubfunctor_eq_top B S hS hCclosed.1
    (toSchemeTheoreticImage B S hS f) (MorphismProperty.of_isPullback hsq hf)
    (isQuasiCompact_of_isPullback B S hS hsq hq)
    (schemeTheoreticImageSubfunctor_toSchemeTheoreticImage_eq_top B S hS f hX)

/-- A quasi-compact immersion of algebraic spaces is an open immersion followed by a closed
immersion. -/
@[stacks 081U]
theorem exists_isOpenImmersion_isClosedImmersion_comp_eq_of_isQuasiCompact
    (hX : IsAlgebraicSpace B S hS X) (f : Z ⟶ X) (hf : IsImmersion B S hS f)
    (hq : IsQuasiCompact B S hS f) :
    ∃ (W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : Z ⟶ W) (i : W ⟶ X),
      IsAlgebraicSpace B S hS W ∧ IsOpenImmersion B S hS j ∧
        IsClosedImmersion B S hS i ∧ j ≫ i = f := by
  have hCclosed : IsClosedSubspace B S hS (schemeTheoreticImageSubfunctor B S hS f) :=
    isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hX
  exact ⟨(schemeTheoreticImageSubfunctor B S hS f).toFunctor,
    toSchemeTheoreticImage B S hS f, (schemeTheoreticImageSubfunctor B S hS f).ι,
    hCclosed.1, isOpenImmersion_toSchemeTheoreticImage B S hS hX f hf hq, hCclosed.2,
    toSchemeTheoreticImage_ι B S hS f⟩

end Factorization

end Space

end AlgebraicGeometry

end
