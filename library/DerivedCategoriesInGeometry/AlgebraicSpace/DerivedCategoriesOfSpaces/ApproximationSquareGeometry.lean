/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationSquareGeometry.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedLiftTransport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement

/-!
# The geometry of an elementary distinguished square with affine étale member

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces with `V` affine
and `U ×_X V` quasi-compact, and let `T ⊆ |X|` be closed with quasi-compact open complement.  Then
`V` and `U ×_X V` are represented by an affine scheme and an open subscheme of it, and the
projection `U ×_X V ⟶ V` has the supported lifting property at `j^{-1}T`.

## Main results

* `AlgebraicGeometry.Space.isCompact_preimage_range_of_isQuasiCompact`
* `AlgebraicGeometry.Space.exists_eds_represented`
* `AlgebraicGeometry.Space.supportedLiftProperty_edsSnd`

## References

* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces with `Y` quasi-compact, and let `G` be an open
subspace of `X` with quasi-compact inclusion.  The preimage of `|G|` in `|Y|` is quasi-compact. -/
theorem isCompact_preimage_range_of_isQuasiCompact {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (f : Y ⟶ X) (G : Subfunctor X)
    (hG : IsOpenSubspace B S hS G) (hGqc : IsQuasiCompact B S hS G.ι) :
    IsCompact (pointsMap B S hS Y f ⁻¹' Set.range (pointsMap B S hS G.toFunctor G.ι)) := by
  have hq' : IsQuasiCompactSpace B S hS (G.preimage f).toFunctor :=
    isQuasiCompactSpace_of_iso B S hS (Subfunctor.isPullback_preimage f G).flip.isoPullback.symm
      (hGqc Y hY hYqc f)
  have := compactSpace_points_of_isQuasiCompactSpace B S hS
    (isOpenSubspace_preimage B S hS f G hX hY hG).1 hq'
  rw [← range_pointsMap_preimage_ι]
  exact isCompact_range (continuous_pointsMap B S hS _)

/-- The point set of the open subspace attached to an open set is that set. -/
private theorem range_openSubspacesOrderIso_symm_of_isOpen
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (W : Set (points B S hS F)) (hW : IsOpen W) :
    Set.range (pointsMap B S hS ((openSubspacesOrderIso B S hS F hF).symm ⟨W, hW⟩).1.toFunctor
      ((openSubspacesOrderIso B S hS F hF).symm ⟨W, hW⟩).1.ι) = W := by
  rw [← openSubspacesOrderIso_apply B S hS F hF, OrderIso.apply_symm_apply]

/-- The point set of the open subspace attached to the complement of a closed set is that
complement. -/
theorem range_openSubspacesOrderIso_symm (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (T : Set (points B S hS F)) (hT : IsClosed T) :
    Set.range (pointsMap B S hS
      ((openSubspacesOrderIso B S hS F hF).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.toFunctor
      ((openSubspacesOrderIso B S hS F hF).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι) = Tᶜ :=
  range_openSubspacesOrderIso_symm_of_isOpen B S hS F hF _ _

/-- The open subspace of `Y` cut out by the preimage of an open subset `W ⊆ |X|` along a morphism
`f : Y ⟶ X` of algebraic spaces is the preimage of the open subspace of `X` cut out by `W`. -/
theorem openSubspacesOrderIso_symm_preimage_of_hom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : Y ⟶ X)
    (W : Set (points B S hS X)) (hW : IsOpen W) (hW' : IsOpen (pointsMap B S hS Y f ⁻¹' W)) :
    ((openSubspacesOrderIso B S hS Y hY).symm ⟨_, hW'⟩).1 =
      ((openSubspacesOrderIso B S hS X hX).symm ⟨W, hW⟩).1.preimage f := by
  set G := (openSubspacesOrderIso B S hS X hX).symm ⟨W, hW⟩
  have hGr := range_openSubspacesOrderIso_symm_of_isOpen B S hS X hX W hW
  have hG' : IsOpenSubspace B S hS (G.1.preimage f) :=
    isOpenSubspace_preimage B S hS f G.1 hX hY G.2
  have : (openSubspacesOrderIso B S hS Y hY).symm ⟨_, hW'⟩ = ⟨_, hG'⟩ := by
    apply (openSubspacesOrderIso B S hS Y hY).injective
    rw [OrderIso.apply_symm_apply]
    apply TopologicalSpace.Opens.ext
    change pointsMap B S hS Y f ⁻¹' W =
      Set.range (pointsMap B S hS (G.1.preimage f).toFunctor (G.1.preimage f).ι)
    rw [range_pointsMap_preimage_ι, hGr]
  rw [this]

/-- The complement of the inverse image of a closed set with quasi-compact complement is again
an open subspace with quasi-compact inclusion. -/
theorem isQuasiCompact_openSubspacesOrderIso_symm_preimage
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : Y ⟶ X)
    (T : Set (points B S hS X)) (hT : IsClosed T)
    (hTqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS X hX).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι)
    (hT' : IsClosed (pointsMap B S hS Y f ⁻¹' T)) :
    IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS Y hY).symm ⟨(pointsMap B S hS Y f ⁻¹' T)ᶜ,
        hT'.isOpen_compl⟩).1.ι := by
  have heq := openSubspacesOrderIso_symm_preimage_of_hom B S hS hX hY f Tᶜ hT.isOpen_compl
    (by simpa only [Set.preimage_compl] using hT'.isOpen_compl)
  simp only [Set.preimage_compl] at heq
  rw [heq]
  exact isQuasiCompact_of_isPullback B S hS (Subfunctor.isPullback_preimage f _) hTqc

section Square

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- An open immersion `j : V' ⟶ V₀` of the big fppf site is isomorphic to the inclusion of its open
range. -/
private theorem exists_iso_openObj_opensRange {V' V₀ : BigFppfOver B S hS} (j : V' ⟶ V₀)
    [_root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j)] :
    ∃ e : V' ≅ openSiteObject B S hS V₀ ((BigFppfOver.toScheme B S hS).map j).opensRange,
      e.hom ≫ openSiteObjectHom B S hS V₀ _ = j := by
  let O := ((BigFppfOver.toScheme B S hS).map j).opensRange
  let isoS := ((BigFppfOver.toScheme B S hS).map j).isoOpensRange
  have hS₁ : isoS.hom ≫ O.ι = (BigFppfOver.toScheme B S hS).map j :=
    Scheme.Hom.isoOpensRange_hom_ι _
  let isoB : (BigFppfOver.forget B S hS).obj V' ≅
      (BigFppfOver.forget B S hS).obj (openSiteObject B S hS V₀ O) :=
    ObjectProperty.isoMk _ isoS
  refine ⟨Over.isoMk isoB ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    change isoS.hom ≫ O.ι ≫ V₀.hom.hom = V'.hom.hom
    rw [← Category.assoc, hS₁]
    exact congrArg (fun φ ↦ φ.hom) (Over.w j)
  · ext
    exact hS₁

/-- The fiber product `U ×_X V` is the preimage of `U` under `V₀ ≅ V ⟶ X`. -/
private theorem exists_iso_preimage {F V₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Uo : Subfunctor F)
    (fV : Ve ⟶ F) (e : Ve ≅ V₀) :
    ∃ i : pullback Uo.ι fV ≅ (Uo.preimage (e.inv ≫ fV)).toFunctor,
      i.hom ≫ (Uo.preimage (e.inv ≫ fV)).ι = pullback.snd Uo.ι fV ≫ e.hom := by
  have hsqI : IsPullback (pullback.fst Uo.ι fV) (pullback.snd Uo.ι fV ≫ e.hom) Uo.ι
      (e.inv ≫ fV) :=
    IsPullback.of_iso (IsPullback.of_hasPullback Uo.ι fV) (Iso.refl _) (Iso.refl _) e
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  exact ⟨hsqI.isoIsPullback _ _ (Subfunctor.isPullback_preimage (e.inv ≫ fV) Uo),
    hsqI.isoIsPullback_hom_snd _ _ _⟩

/-- If `V` is affine and
`U ×_X V` is quasi-compact, then `V ≅ h_{V₀}` for an affine `V₀`, and `U ×_X V ≅ h_O` for a
quasi-compact open `O` of `V₀`, compatibly with the projection `U ×_X V ⟶ V` and the inclusion of
`O`. -/
theorem exists_eds_represented (hVaff : IsAffineSpace B S hS Ve)
    (hUVqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1) :
    ∃ (V₀ : BigFppfOver B S hS) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj V₀))
      (O : ((BigFppfOver.toScheme B S hS).obj V₀).Opens)
      (_ : IsCompact (O : Set ((BigFppfOver.toScheme B S hS).obj V₀)))
      (eV : edsEtale B S hS hsq ≅ ⟨yoneda.obj V₀, isAlgebraicSpace_yoneda B S hS V₀⟩)
      (eI : edsInter B S hS hsq ≅
        ⟨yoneda.obj (openSiteObject B S hS V₀ O), isAlgebraicSpace_yoneda B S hS _⟩),
      eI.hom ≫ representedSpaceMap B S hS (openSiteObjectHom B S hS V₀ O) = edsSnd B S hS hsq ≫
        eV.hom := by
  obtain ⟨V₀, hV₀, ⟨e₀⟩⟩ := hVaff
  let eV : edsEtale B S hS hsq ≅ ⟨yoneda.obj V₀, isAlgebraicSpace_yoneda B S hS V₀⟩ :=
    ObjectProperty.isoMk _ e₀
  let G := Uo.preimage (e₀.inv ≫ fV)
  have hG : IsOpenSubspace B S hS G := isOpenSubspace_preimage B S hS (e₀.inv ≫ fV) Uo W.2
    (isAlgebraicSpace_yoneda B S hS V₀) hsq.isOpenSubspace
  obtain ⟨V', j, e, hj, he⟩ := exists_openImmersion_of_isOpenSubspace B S hS V₀ G hG
  let O := ((BigFppfOver.toScheme B S hS).map j).opensRange
  obtain ⟨isoBig, hisoBig⟩ := exists_iso_openObj_opensRange B S hS j
  obtain ⟨isoP, hP⟩ := exists_iso_preimage B S hS Uo fV e₀
  let eI : edsInter B S hS hsq ≅
      ⟨yoneda.obj (openSiteObject B S hS V₀ O), isAlgebraicSpace_yoneda B S hS _⟩ :=
    ObjectProperty.isoMk _ (isoP ≪≫ e.symm ≪≫ yoneda.mapIso isoBig)
  have := compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
    (isQuasiCompactSpace_of_iso B S hS (isoP ≪≫ e.symm) hUVqc)
  refine ⟨V₀, hV₀, O, ?_, eV, eI, ?_⟩
  · change IsCompact (Set.range ((BigFppfOver.toScheme B S hS).map j).base)
    exact isCompact_range ((BigFppfOver.toScheme B S hS).map j).base.hom.continuous
  · apply ObjectProperty.hom_ext
    change (isoP.hom ≫ e.inv ≫ yoneda.map isoBig.hom) ≫ yoneda.map (openSiteObjectHom B S hS V₀ O) =
      pullback.snd Uo.ι fV ≫ e₀.hom
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hisoBig, ← he, Iso.inv_hom_id_assoc,
      hP]

/-- Let the inclusion of the complement of a closed subset `T` of `|X|` be quasi-compact.  Under a
morphism from an affine scheme to `X`, the preimage of the complement is quasi-compact. -/
theorem isCompact_preimage_compl_of_isAffine {X : AlgebraicSpaces B S hS}
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hTqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι)
    (V₀ : BigFppfOver B S hS) (hV₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj V₀))
    (f : yoneda.obj V₀ ⟶ X.1) :
    IsCompact (pointsMap B S hS (yoneda.obj V₀) f ⁻¹' Tᶜ) := by
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  have h := isCompact_preimage_range_of_isQuasiCompact B S hS X.2
    (isAlgebraicSpace_yoneda B S hS V₀) (isQuasiCompactSpace_yoneda_of_isAffine B S hS V₀ hV₀)
    f G.1 G.2 hTqc
  rwa [range_openSubspacesOrderIso_symm B S hS X.1 X.2 T hT] at h

/-- Let `V` be affine, `U ×_X V` quasi-compact and `T ⊆ |X|` closed with quasi-compact open
complement. Then the projection `U ×_X V ⟶ V` has the supported lifting property at the preimage of
`T`. -/
theorem supportedLiftProperty_edsSnd (hVaff : IsAffineSpace B S hS Ve)
    (hUVqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1)
    (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (hTqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS W.1 W.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι) :
    SupportedLiftProperty B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)
      (pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹' T) := by
  obtain ⟨V₀, hV₀, O, hO, eV, eI, hcomm⟩ := exists_eds_represented B S hS hsq hVaff hUVqc
  let Zs' : Set (points B S hS (yoneda.obj V₀)) :=
    pointsMap B S hS (yoneda.obj V₀) eV.inv.hom ⁻¹'
      (pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹' T)
  let Z : Set ((BigFppfOver.toScheme B S hS).obj V₀) := (pointsEquivScheme B S hS V₀).symm ⁻¹' Zs'
  have hZ' : (pointsEquivScheme B S hS V₀) ⁻¹' Z = Zs' := by
    ext p
    simp [Z]
  have hZs'c : IsClosed Zs' :=
    (hT.preimage (continuous_pointsMap B S hS _)).preimage (continuous_pointsMap B S hS _)
  have hZc : IsClosed Z := hZs'c.preimage (schemePointsHomeomorph B S hS V₀).symm.continuous
  have hZcpt : IsCompact Zᶜ := by
    have h₁ := isCompact_preimage_compl_of_isAffine B S hS T hT hTqc V₀ hV₀
      (eV.inv.hom ≫ (edsEtaleHom B S hS hsq).hom)
    rw [pointsMap_comp, Set.preimage_comp] at h₁
    exact (schemePointsHomeomorph B S hS V₀).symm.isCompact_preimage.2 h₁
  have h := supportedLiftProperty_of_iso B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)
    (representedSpaceMap B S hS (openSiteObjectHom B S hS V₀ O))
    (isEtale_representedSpaceMap_openIncl B S hS V₀ O) eI eV hcomm _
    (supportedLiftProperty_representedOpen B S hS V₀ O hO Z hZc hZcpt)
  have hset : pointsMap B S hS (edsEtale B S hS hsq).1 eV.hom.hom ⁻¹' Zs' =
      pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹' T := by
    have : eV.hom.hom ≫ eV.inv.hom = 𝟙 (edsEtale B S hS hsq).1 :=
      congrArg (fun φ ↦ φ.hom) eV.hom_inv_id
    simp only [Zs']
    rw [← Set.preimage_comp, ← pointsMap_comp, this, pointsMap_id, Set.preimage_id]
  rwa [hZ', hset] at h

end Square

end AlgebraicGeometry.Space
