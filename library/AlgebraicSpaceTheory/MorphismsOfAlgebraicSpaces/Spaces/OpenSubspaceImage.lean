/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# The image of an open subspace under an étale morphism

The image of an open subspace of an algebraic space under an étale morphism is an open subspace, and
it is quasi-compact if the given one is. An open subspace quasi-affine over an affine scheme is a
quasi-compact scheme.

## Main results

* `AlgebraicGeometry.Space.exists_isQuasiAffine_iso_of_isQuasiAffineHom`: an algebraic space
  quasi-affine over an affine scheme is a quasi-affine scheme.
* `AlgebraicGeometry.Space.isEtale_ι_of_isOpenSubspace`: the inclusion of an open subspace is étale.
* `AlgebraicGeometry.Space.isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale`,
  `AlgebraicGeometry.Space.isQuasiCompactSpace_openSubspaceOfPoints_range_comp_of_isEtale`: the
  image of a (quasi-compact) open subspace under an étale morphism is a (quasi-compact) open
  subspace.
* `AlgebraicGeometry.Space.isOpenSubspace_isQuasiCompactSpace_image_of_isQuasiAffineHom`: the case
  used in the proof of [Stacks, Tag 03XW].

## References

* [Stacks Project, Tag 01SL](https://stacks.math.columbia.edu/tag/01SL)
* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Algebraic spaces quasi-affine over an affine scheme -/

/-- The inverse image on the site of a property of morphisms of schemes which contains identities
and respects isomorphisms does so too. -/
private theorem inverseImage_containsIdentities_and_respectsIso
    (P : MorphismProperty Scheme.{u}) (_ : P.ContainsIdentities) (_ : P.RespectsIso) :
    MorphismProperty.ContainsIdentities
        (P.inverseImage (BigFppfOver.toScheme B S hS)) ∧
      MorphismProperty.RespectsIso (P.inverseImage (BigFppfOver.toScheme B S hS)) :=
  ⟨MorphismProperty.ContainsIdentities.inverseImage (BigFppfOver.toScheme B S hS),
    MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)⟩

/-- The source of a quasi-affine morphism of algebraic spaces over `S` whose target is an affine
scheme of the site is represented by a quasi-affine scheme. -/
theorem exists_isQuasiAffine_iso_of_isQuasiAffineHom
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : BigFppfOver B S hS}
    (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z)) {f : F ⟶ yoneda.obj Z}
    (hf : IsQuasiAffineHom B S hS f) :
    ∃ W : BigFppfOver B S hS,
      Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
        Nonempty (yoneda.obj W ≅ F) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := hf ⟨Z, hZ⟩ (𝟙 (yoneda.obj Z))
  exact ⟨W, hW, ⟨e.trans (IsPullback.of_id_snd (f := f)).isoPullback.symm⟩⟩

/-- The source of a quasi-affine morphism of algebraic spaces over `S` whose target is an affine
scheme of the site is quasi-compact ([Stacks, Tag 01SL]). -/
theorem isQuasiCompactSpace_of_isQuasiAffineHom
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : BigFppfOver B S hS}
    (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z)) {f : F ⟶ yoneda.obj Z}
    (hf : IsQuasiAffineHom B S hS f) :
    IsQuasiCompactSpace B S hS F := by
  obtain ⟨W, hW, ⟨e⟩⟩ := exists_isQuasiAffine_iso_of_isQuasiAffineHom hZ hf
  obtain ⟨hs₁, hs₂⟩ := inverseImage_containsIdentities_and_respectsIso (B := B) (S := S)
    (hS := hS) (@AlgebraicGeometry.Surjective.{u})
    MorphismProperty.IsMultiplicative.toContainsIdentities inferInstance
  obtain ⟨he₁, he₂⟩ := inverseImage_containsIdentities_and_respectsIso (B := B) (S := S)
    (hS := hS) (@AlgebraicGeometry.Etale.{u})
    MorphismProperty.IsMultiplicative.toContainsIdentities inferInstance
  exact ⟨W, e.hom, hW.toCompactSpace, MorphismProperty.presheaf_of_isIso _ e.hom,
    isEtale_of_presheaf_etale B S hS (MorphismProperty.presheaf_of_isIso _ e.hom)⟩

/-- An open subspace of a base change `T' ×[T] X` which is quasi-affine over the affine scheme `T'`
is a quasi-compact scheme. -/
theorem isRepresentable_of_isQuasiAffineHom_openSubspace
    {T' T : BigFppfOver B S hS} (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    (t : T' ⟶ T) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T)
    (V : Subfunctor (pullback (yoneda.map t) f))
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f)) :
    V.toFunctor.IsRepresentable ∧ IsQuasiCompactSpace B S hS V.toFunctor := by
  obtain ⟨W, -, ⟨e⟩⟩ := exists_isQuasiAffine_iso_of_isQuasiAffineHom hT' hVqa
  exact ⟨Functor.IsRepresentable.mk' e,
    isQuasiCompactSpace_of_isQuasiAffineHom hT' hVqa⟩

/-! ### Étaleness of inclusions and base changes -/

/-- A morphism of presheaves which is étale after every representable base change is étale. -/
private theorem isEtale_of_presheaf_etale_source
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsEtale B S hS f := by
  have := isMultiplicative_presheaf_etale B S hS
  exact fun _ φ hφ ↦ MorphismProperty.comp_mem _ φ f hφ hf

/-- The inclusion of an open subspace of an algebraic space over `S` is étale. -/
theorem isEtale_ι_of_isOpenSubspace {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : Subfunctor F}
    (hV : IsOpenSubspace B S hS V) : IsEtale B S hS V.ι :=
  isEtale_of_presheaf_etale_source (presheaf_etale_of_isOpenImmersion B S hS hV.2)

/-- The projection `T' ×[T] X ⟶ X` is étale for every étale morphism of schemes `t : T' ⟶ T` of the
site. -/
theorem isEtale_pullback_snd_yoneda_map
    {T' T : BigFppfOver B S hS} {t : T' ⟶ T}
    (ht : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map t))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T) :
    IsEtale B S hS (pullback.snd (yoneda.map t) f) :=
  isEtale_of_presheaf_etale_source (presheaf_of_isPullback B S hS
    (IsPullback.of_hasPullback (yoneda.map t) f)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ t).2 ht))

/-! ### The image of an open subspace along an étale morphism -/

variable {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of presheaves factors through the subspace cut out by the image of its points. -/
theorem range_le_openSubspaceOfPoints_range_pointsMap
    {A F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (h : A ⟶ F) :
    Subfunctor.range h ≤ openSubspaceOfPoints B S hS F
      (Set.range (pointsMap B S hS A h)) := by
  intro T x hx
  obtain ⟨a, rfl⟩ := hx
  rw [mem_openSubspaceOfPoints_iff]
  have he : yonedaEquiv.symm (h.app T a) = yonedaEquiv.symm a ≫ h := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [he, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

/-- The image on points of an open subspace under an étale morphism of algebraic spaces over `S` is
open. -/
theorem isOpen_range_pointsMap_ι_comp_of_isEtale
    (hY : IsAlgebraicSpace B S hS Y) (hX : IsAlgebraicSpace B S hS X) {g : Y ⟶ X}
    (hg : IsEtale B S hS g) {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V) :
    IsOpen (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g))) := by
  rw [pointsMap_comp, Set.range_comp]
  exact isOpenMap_pointsMap_of_isEtale B S hS g hY hX hg _
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS V.ι hV.2)

/-- The image of an open subspace `V` of `Y` under an étale morphism `g : Y ⟶ X` of algebraic spaces
over `S` is an open subspace of `X`. -/
theorem isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale
    (hY : IsAlgebraicSpace B S hS Y) (hX : IsAlgebraicSpace B S hS X) {g : Y ⟶ X}
    (hg : IsEtale B S hS g) {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V) :
    IsOpenSubspace B S hS (openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)))) :=
  isOpenSubspace_openSubspaceOfPoints B S hS hX _
    (isOpen_range_pointsMap_ι_comp_of_isEtale hY hX hg hV)

/-- The image of a quasi-compact open subspace `V` of `Y` under an étale morphism `g : Y ⟶ X` of
algebraic spaces over `S` is quasi-compact. -/
theorem isQuasiCompactSpace_openSubspaceOfPoints_range_comp_of_isEtale
    (hY : IsAlgebraicSpace B S hS Y) (hX : IsAlgebraicSpace B S hS X) {g : Y ⟶ X}
    (hg : IsEtale B S hS g) {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V)
    (hVqc : IsQuasiCompactSpace B S hS V.toFunctor) :
    IsQuasiCompactSpace B S hS (openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)))).toFunctor := by
  have := isMultiplicative_presheaf_etale B S hS
  set U := openSubspaceOfPoints B S hS X
    (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)))
  have hU : IsOpenSubspace B S hS U :=
    isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale hY hX hg hV
  set j := Subfunctor.lift (V.ι ≫ g) (range_le_openSubspaceOfPoints_range_pointsMap (V.ι ≫ g))
  have hj : j ≫ U.ι = V.ι ≫ g := Subfunctor.lift_ι _ _
  have hjEt : IsEtale B S hS j :=
    isEtale_of_isEtale_over B S hS hV.1 hU.1 hX j (V.ι ≫ g) U.ι
      (isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace hV) hg)
      (isEtale_ι_of_isOpenSubspace hU) hj
  obtain ⟨W, a, hWc, hasurj, haet⟩ := hVqc
  refine ⟨W, a ≫ j, hWc, ?_, isEtale_comp B S hS haet hjEt⟩
  refine (presheafSurjective_iff_isSurjective_yoneda B S hS U.toFunctor hU.1 W (a ≫ j)).2 ?_
  have hιinj : Function.Injective (pointsMap B S hS U.toFunctor U.ι) :=
    pointsMap_injective_of_mono B S hS U.ι
  intro y
  have hmem : pointsMap B S hS U.toFunctor U.ι y ∈
      Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)) := by
    rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS
      (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)))]
    exact ⟨y, rfl⟩
  obtain ⟨v, hv⟩ := hmem
  obtain ⟨w, hw⟩ := isSurjective_of_presheafSurjective B S hS a hasurj v
  refine ⟨w, hιinj ?_⟩
  rwa [← pointsMap_comp_apply, Category.assoc, hj, pointsMap_comp_apply, hw]

/-- Let `t : T' ⟶ T` be an étale morphism of schemes of the site with `T'` affine, `X` an algebraic
space over `T`, and `V` an open subspace of `T' ×[T] X` which is quasi-affine over `T'`. The image
of `V` in `X` is a quasi-compact open subspace. This is the first step of the proof of [Stacks, Tag
03XW]. -/
theorem isOpenSubspace_isQuasiCompactSpace_image_of_isQuasiAffineHom
    {T' T : BigFppfOver B S hS} (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    {t : T' ⟶ T} (ht : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map t))
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ yoneda.obj T)
    (V : Subfunctor (pullback (yoneda.map t) f))
    (hV : IsOpenSubspace B S hS V)
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f)) :
    IsOpenSubspace B S hS (openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))) ∧
      IsQuasiCompactSpace B S hS (openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).toFunctor :=
  have hP : IsAlgebraicSpace B S hS (pullback (yoneda.map t) f) :=
    isAlgebraicSpace_pullback B S hS (yoneda.map t) f (isAlgebraicSpace_yoneda B S hS T')
      hX (isAlgebraicSpace_yoneda B S hS T)
  have hg : IsEtale B S hS (pullback.snd (yoneda.map t) f) :=
    isEtale_pullback_snd_yoneda_map ht f
  ⟨isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale hP hX hg hV,
    isQuasiCompactSpace_openSubspaceOfPoints_range_comp_of_isEtale hP hX hg hV
      (isQuasiCompactSpace_of_isQuasiAffineHom hT' hVqa)⟩

end AlgebraicGeometry.Space

end
