/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/DenseOpenAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.OpenFamilyGlue
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparatedEqualizer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen

/-!
# Glueing morphisms that agree on a scheme-theoretically dense open subscheme

Let `gᵢ : Z ⟶ Y` be finitely many morphisms of schemes and `W ⊆ Y` open.

## Main results

* `AlgebraicGeometry.Space.existsUnique_glueHom_unionPreimageObj_of_eq_on_dense`: morphisms from the
  `gᵢ⁻¹(W)` to a separated algebraic space that agree on a scheme-theoretically dense open subscheme
  of `Z` glue uniquely to `⋃ᵢ gᵢ⁻¹(W)`.

## References

* [Stacks Project, Tag 084N](https://stacks.math.columbia.edu/tag/084N)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Scheme-theoretic density in an open subscheme -/

/-- A morphism of the site is a monomorphism if its morphism of schemes is. -/
theorem mono_of_mono_map_toScheme {A D : BigFppfOver B S hS} (j : A ⟶ D)
    (hj : Mono ((BigFppfOver.toScheme B S hS).map j)) : Mono j :=
  ⟨fun {_} g₁ g₂ h ↦ BigFppfOver.map_toScheme_injective B S hS
    ((cancel_mono ((BigFppfOver.toScheme B S hS).map j)).1 (by
      rw [← Functor.map_comp, ← Functor.map_comp, h]))⟩

/-- If the scheme-theoretic image of the quasi-compact morphism `v ≫ j` is everything and `j` is an
open immersion, then the scheme-theoretic image of `v` is everything. -/
theorem schemeTheoreticImageSubfunctor_yoneda_eq_top_of_comp {V O D : BigFppfOver B S hS}
    (v : V ⟶ O) (j : O ⟶ D)
    [hji : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j)]
    [AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map (v ≫ j))]
    (hdense : schemeTheoreticImageSubfunctor B S hS (yoneda.map (v ≫ j)) = ⊤) :
    schemeTheoreticImageSubfunctor B S hS (yoneda.map v) = ⊤ := by
  have hmono : Mono j := mono_of_mono_map_toScheme B S hS j inferInstance
  have hsq : IsPullback (𝟙 V) v (v ≫ j) j := .of_horiz_isIso_mono ⟨by simp⟩
  have hpb : IsPullback (pullback.fst (v ≫ j) j) (pullback.snd (v ≫ j) j) (v ≫ j) j :=
    IsPullback.of_hasPullback (v ≫ j) j
  have he : (hpb.isoIsPullback V O hsq).hom ≫ v = pullback.snd (v ≫ j) j :=
    IsPullback.isoIsPullback_hom_snd V O hpb hsq
  have hiso : IsIso (yoneda.map (hpb.isoIsPullback V O hsq).hom) := inferInstance
  have hepi : Epi (yoneda.map (hpb.isoIsPullback V O hsq).hom) := IsIso.epi_of_iso _
  have hrange : Subfunctor.range (yoneda.map (pullback.snd (v ≫ j) j)) =
      Subfunctor.range (yoneda.map v) := by
    rw [← he, Functor.map_comp, Subfunctor.range_comp,
      @Subfunctor.range_eq_top _ _ _ _ (yoneda.map (hpb.isoIsPullback V O hsq).hom) hepi,
      Subfunctor.image_top]
  have h089E := schemeTheoreticImageSubfunctor_pullback_snd_yoneda_of_flat B S hS j (v ≫ j)
  rw [hdense] at h089E
  rw [schemeTheoreticImageSubfunctor_congr_range B S hS (yoneda.map v)
      (yoneda.map (pullback.snd (v ≫ j) j)) (isAlgebraicSpace_yoneda B S hS O) hrange.symm,
    h089E]
  exact (Subfunctor.preimage_eq_top_iff ⊤ (yoneda.map j)).2 le_top

/-! ### Morphisms to an open subscheme -/

/-- The factorization of a morphism of the site through an open subscheme that contains its image.
-/
def openSubObjLift (T : BigFppfOver B S hS) (U : T.left.obj.Opens) {A : BigFppfOver B S hS}
    (a : A ⟶ T) (ha : Set.range ⇑((BigFppfOver.toScheme B S hS).map a) ⊆ (U : Set T.left.obj)) :
    A ⟶ BigFppfOver.openSubObj B S hS T U :=
  Over.homMk
    (ObjectProperty.homMk
      (Y := B.obj (BigFppfOver.contains_opens B T.left.property U))
      (IsOpenImmersion.lift U.ι ((BigFppfOver.toScheme B S hS).map a) (by rwa [U.range_ι])))
    (by
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom]
      change IsOpenImmersion.lift U.ι ((BigFppfOver.toScheme B S hS).map a) _ ≫ U.ι ≫ T.hom.hom
        = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac,
        show (BigFppfOver.toScheme B S hS).map a = B.inclusion.map a.left from rfl,
        show (Over.hom T).hom = B.inclusion.map T.hom from rfl,
        show (Over.hom A).hom = B.inclusion.map A.hom from rfl, ← Functor.map_comp, Over.w])

/-- The factorization on schemes, followed by the inclusion, is the morphism. -/
theorem openSubObjLift_toScheme_comp (T : BigFppfOver B S hS) (U : T.left.obj.Opens)
    {A : BigFppfOver B S hS} (a : A ⟶ T)
    (ha : Set.range ⇑((BigFppfOver.toScheme B S hS).map a) ⊆ (U : Set T.left.obj)) :
    (BigFppfOver.toScheme B S hS).map (openSubObjLift B S hS T U a ha) ≫ U.ι =
      (BigFppfOver.toScheme B S hS).map a :=
  IsOpenImmersion.lift_fac _ _ _

/-- The inclusion of an open subscheme in the site is the inclusion of schemes. -/
theorem openSubHom_toScheme (T : BigFppfOver B S hS) (U : T.left.obj.Opens) :
    (BigFppfOver.toScheme B S hS).map (BigFppfOver.openSubHom B S hS T U) = U.ι :=
  rfl

/-- The inclusion of an open subscheme is a monomorphism of the site. -/
theorem mono_openSubHom (T : BigFppfOver B S hS) (U : T.left.obj.Opens) :
    Mono (BigFppfOver.openSubHom B S hS T U) :=
  mono_of_mono_map_toScheme B S hS _ (by rw [openSubHom_toScheme]; infer_instance)

/-- The factorization followed by the inclusion is the morphism. -/
theorem openSubObjLift_comp_openSubHom (T : BigFppfOver B S hS) (U : T.left.obj.Opens)
    {A : BigFppfOver B S hS} (a : A ⟶ T)
    (ha : Set.range ⇑((BigFppfOver.toScheme B S hS).map a) ⊆ (U : Set T.left.obj)) :
    openSubObjLift B S hS T U a ha ≫ BigFppfOver.openSubHom B S hS T U = a :=
  BigFppfOver.map_toScheme_injective B S hS
    (show (BigFppfOver.toScheme B S hS).map (openSubObjLift B S hS T U a ha ≫
        BigFppfOver.openSubHom B S hS T U) = (BigFppfOver.toScheme B S hS).map a by
      rw [Functor.map_comp, openSubHom_toScheme, openSubObjLift_toScheme_comp])

/-! ### The intersection of two members of the covering -/

section UnionPreimage

variable (Z : BigFppfOver B S hS) {Y : Scheme.{u}} {n : ℕ}
    (g : Fin n → (Z.left.obj ⟶ Y)) (W : Y.Opens)

/-- The inclusion of `gᵢ⁻¹(W)` in `Z`. -/
def preimageObjι (i : Fin n) : preimageObj B S hS Z g W i ⟶ Z :=
  BigFppfOver.openSubHom B S hS Z (g i ⁻¹ᵁ W)

/-- The morphism of schemes underlying `preimageObjι` is the inclusion. -/
theorem preimageObjι_toScheme (i : Fin n) :
    (BigFppfOver.toScheme B S hS).map (preimageObjι B S hS Z g W i) = (g i ⁻¹ᵁ W).ι :=
  rfl

/-- The inclusion of `gᵢ⁻¹(W)` in `Z` is a monomorphism. -/
theorem mono_preimageObjι (i : Fin n) : Mono (preimageObjι B S hS Z g W i) :=
  mono_openSubHom B S hS Z (g i ⁻¹ᵁ W)

/-- The inclusion of `⋃ᵢ gᵢ⁻¹(W)` in `Z`. -/
def unionPreimageObjι : unionPreimageObj B S hS Z g W ⟶ Z :=
  BigFppfOver.openSubHom B S hS Z (unionPreimageOpens B S hS Z g W)

/-- The morphism of schemes underlying `unionPreimageObjι` is the inclusion. -/
theorem unionPreimageObjι_toScheme :
    (BigFppfOver.toScheme B S hS).map (unionPreimageObjι B S hS Z g W) =
      (unionPreimageOpens B S hS Z g W).ι :=
  rfl

/-- The inclusions of `gᵢ⁻¹(W)` in the union and of the union in `Z` compose to that of `gᵢ⁻¹(W)` in
`Z`. -/
theorem unionPreimageIncl_comp_unionPreimageObjι (i : Fin n) :
    unionPreimageIncl B S hS Z g W i ≫ unionPreimageObjι B S hS Z g W =
      preimageObjι B S hS Z g W i :=
  BigFppfOver.map_toScheme_injective B S hS
    (show (BigFppfOver.toScheme B S hS).map
        (unionPreimageIncl B S hS Z g W i ≫ unionPreimageObjι B S hS Z g W) =
      (BigFppfOver.toScheme B S hS).map (preimageObjι B S hS Z g W i) by
      rw [Functor.map_comp, unionPreimageIncl_toScheme, unionPreimageObjι_toScheme,
        preimageObjι_toScheme]
      exact Scheme.homOfLE_ι _ _)

/-- The intersection of `gᵢ⁻¹(W)` and `gᵢ'⁻¹(W)`, as an object of the site. -/
abbrev overlapObj (i i' : Fin n) : BigFppfOver B S hS :=
  BigFppfOver.openSubObj B S hS Z (g i ⁻¹ᵁ W ⊓ g i' ⁻¹ᵁ W)

/-- The inclusion of the intersection in `Z`. -/
def overlapObjι (i i' : Fin n) : overlapObj B S hS Z g W i i' ⟶ Z :=
  BigFppfOver.openSubHom B S hS Z (g i ⁻¹ᵁ W ⊓ g i' ⁻¹ᵁ W)

/-- The morphism of schemes underlying `overlapObjι` is the inclusion. -/
theorem overlapObjι_toScheme (i i' : Fin n) :
    (BigFppfOver.toScheme B S hS).map (overlapObjι B S hS Z g W i i') =
      (g i ⁻¹ᵁ W ⊓ g i' ⁻¹ᵁ W).ι :=
  rfl

/-- The inclusion of the intersection in `gᵢ⁻¹(W)`. -/
def overlapInclLeft (i i' : Fin n) :
    overlapObj B S hS Z g W i i' ⟶ preimageObj B S hS Z g W i :=
  openSubObjLift B S hS Z (g i ⁻¹ᵁ W) (overlapObjι B S hS Z g W i i')
    (by rw [overlapObjι_toScheme, Scheme.Opens.range_ι]; exact fun _ hx ↦ hx.1)

/-- The inclusion of the intersection in `gᵢ'⁻¹(W)`. -/
def overlapInclRight (i i' : Fin n) :
    overlapObj B S hS Z g W i i' ⟶ preimageObj B S hS Z g W i' :=
  openSubObjLift B S hS Z (g i' ⁻¹ᵁ W) (overlapObjι B S hS Z g W i i')
    (by rw [overlapObjι_toScheme, Scheme.Opens.range_ι]; exact fun _ hx ↦ hx.2)

/-- The inclusions of the intersection in `gᵢ⁻¹(W)` and of this in `Z` compose to that of the
intersection. -/
theorem overlapInclLeft_comp_preimageObjι (i i' : Fin n) :
    overlapInclLeft B S hS Z g W i i' ≫ preimageObjι B S hS Z g W i =
      overlapObjι B S hS Z g W i i' :=
  openSubObjLift_comp_openSubHom B S hS Z _ _ _

/-- The inclusions of the intersection in `gᵢ'⁻¹(W)` and of this in `Z` compose to that of the
intersection. -/
theorem overlapInclRight_comp_preimageObjι (i i' : Fin n) :
    overlapInclRight B S hS Z g W i i' ≫ preimageObjι B S hS Z g W i' =
      overlapObjι B S hS Z g W i i' :=
  openSubObjLift_comp_openSubHom B S hS Z _ _ _

/-- Two morphisms to `gᵢ⁻¹(W)` and `gᵢ'⁻¹(W)` that agree in `Z` factor through the intersection. -/
theorem exists_factor_overlapObj {T : BigFppfOver B S hS} (i i' : Fin n)
    (a : T ⟶ preimageObj B S hS Z g W i) (a' : T ⟶ preimageObj B S hS Z g W i')
    (h : a ≫ preimageObjι B S hS Z g W i = a' ≫ preimageObjι B S hS Z g W i') :
    ∃ b : T ⟶ overlapObj B S hS Z g W i i',
      b ≫ overlapInclLeft B S hS Z g W i i' = a ∧
        b ≫ overlapInclRight B S hS Z g W i i' = a' := by
  have hr : Set.range ⇑((BigFppfOver.toScheme B S hS).map
      (a ≫ preimageObjι B S hS Z g W i)) ⊆
      ((g i ⁻¹ᵁ W ⊓ g i' ⁻¹ᵁ W : Z.left.obj.Opens) : Set Z.left.obj) := by
    refine Set.subset_inter ?_ ?_
    · rw [Functor.map_comp, preimageObjι_toScheme]
      refine Set.Subset.trans ?_ (Scheme.Opens.range_ι _).subset
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
    · rw [h, Functor.map_comp, preimageObjι_toScheme]
      refine Set.Subset.trans ?_ (Scheme.Opens.range_ι _).subset
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
  have hb : openSubObjLift B S hS Z (g i ⁻¹ᵁ W ⊓ g i' ⁻¹ᵁ W)
      (a ≫ preimageObjι B S hS Z g W i) hr ≫ overlapObjι B S hS Z g W i i' =
      a ≫ preimageObjι B S hS Z g W i :=
    openSubObjLift_comp_openSubHom B S hS Z _ _ hr
  refine ⟨openSubObjLift B S hS Z _ _ hr, ?_, ?_⟩
  · have := mono_preimageObjι B S hS Z g W i
    refine (cancel_mono (preimageObjι B S hS Z g W i)).1 ?_
    rw [Category.assoc, overlapInclLeft_comp_preimageObjι, hb]
  · have := mono_preimageObjι B S hS Z g W i'
    refine (cancel_mono (preimageObjι B S hS Z g W i')).1 ?_
    rw [Category.assoc, overlapInclRight_comp_preimageObjι, hb, h]

/-! ### The glued morphism -/

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `v : V ⟶ Z` be a quasi-compact open immersion with scheme-theoretically dense image that is
contained in every `gᵢ⁻¹(W)`. Then `V` is a scheme-theoretically dense open subscheme of the
intersection of two of these. -/
theorem exists_dense_hom_overlapObj {V : BigFppfOver B S hS} (v : V ⟶ Z)
    (hvo : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map v))
    (hvq : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map v))
    (hvdense : schemeTheoreticImageSubfunctor B S hS (yoneda.map v) = ⊤)
    (vp : ∀ i, V ⟶ preimageObj B S hS Z g W i)
    (hvp : ∀ i, vp i ≫ preimageObjι B S hS Z g W i = v) (i i' : Fin n) :
    ∃ vo : V ⟶ overlapObj B S hS Z g W i i', vo ≫ overlapInclLeft B S hS Z g W i i' = vp i ∧
      vo ≫ overlapInclRight B S hS Z g W i i' = vp i' ∧
        AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map vo) ∧
          schemeTheoreticImageSubfunctor B S hS (yoneda.map vo) = ⊤ := by
  obtain ⟨vo, hvoL, hvoR⟩ := exists_factor_overlapObj B S hS Z g W i i' (vp i) (vp i')
    (by rw [hvp i, hvp i'])
  obtain rfl : vo ≫ overlapObjι B S hS Z g W i i' = v := by
    rw [← overlapInclLeft_comp_preimageObjι B S hS Z g W i i', ← Category.assoc, hvoL, hvp i]
  have hι : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (overlapObjι B S hS Z g W i i')) := by
    rw [overlapObjι_toScheme]
    infer_instance
  refine ⟨vo, hvoL, hvoR, ?_, schemeTheoreticImageSubfunctor_yoneda_eq_top_of_comp B S hS vo
    (overlapObjι B S hS Z g W i i') hvdense⟩
  rw [Functor.map_comp] at hvo
  exact IsOpenImmersion.of_comp _
    ((BigFppfOver.toScheme B S hS).map (overlapObjι B S hS Z g W i i'))

/-- Let `X` be separated over `S`, and `v : V ⟶ Z` a quasi-compact open immersion with
scheme-theoretically dense image that is contained in every `gᵢ⁻¹(W)`. If morphisms `φ i` from the
`gᵢ⁻¹(W)` to `X` agree on `V`, then `φ i` and `φ i'` agree on the intersection. -/
theorem eq_comp_overlapIncl_of_eq_on_dense (hX : IsAlgebraicSpace B S hS X)
    (q : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) (hq : IsSeparated B S hS q)
    {V : BigFppfOver B S hS} (v : V ⟶ Z)
    (hvo : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map v))
    (hvq : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map v))
    (hvdense : schemeTheoreticImageSubfunctor B S hS (yoneda.map v) = ⊤)
    (vp : ∀ i, V ⟶ preimageObj B S hS Z g W i)
    (hvp : ∀ i, vp i ≫ preimageObjι B S hS Z g W i = v)
    (φ : ∀ i, (yoneda.obj (preimageObj B S hS Z g W i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X)
    (hagree : ∀ i i', yoneda.map (vp i) ≫ φ i = yoneda.map (vp i') ≫ φ i') (i i' : Fin n) :
    yoneda.map (overlapInclLeft B S hS Z g W i i') ≫ φ i =
      yoneda.map (overlapInclRight B S hS Z g W i i') ≫ φ i' := by
  obtain ⟨vo, hvoL, hvoR, hvoo, hvodense⟩ :=
    exists_dense_hom_overlapObj B S hS Z g W v hvo hvq hvdense vp hvp i i'
  refine eq_of_eq_on_of_schemeTheoreticImageSubfunctor_eq_top B S hS
    (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS))))
    (isAlgebraicSpace_yoneda B S hS (overlapObj B S hS Z g W i i')) hX
    ((yoneda.map (overlapInclLeft B S hS Z g W i i') ≫ φ i) ≫ q) q _ _ rfl
    ((isTerminalYonedaTerminalObj B S hS).hom_ext _ _) (Subfunctor.range (yoneda.map vo)) ?_ ?_ hq
  · refine (cancel_epi (Subfunctor.toRange (yoneda.map vo))).1 ?_
    simp only [← Category.assoc, Subfunctor.toRange_ι, ← Functor.map_comp, hvoL, hvoR]
    exact hagree i i'
  · rw [schemeTheoreticImageSubfunctor_congr_range B S hS
      (Subfunctor.range (yoneda.map vo)).ι (yoneda.map vo)
      (isAlgebraicSpace_yoneda B S hS (overlapObj B S hS Z g W i i'))
      (by rw [Subfunctor.range_ι])]
    exact hvodense

/-- Let `X`, `v` and `φ` be as in `eq_comp_overlapIncl_of_eq_on_dense`. If `a : T ⟶ gᵢ⁻¹(W)` and `a'
: T ⟶ gᵢ'⁻¹(W)` are equal as morphisms to the union, then `φ i` after `a` is `φ i'` after `a'`. -/
theorem agree_unionPreimageIncl_of_eq_on_dense (hX : IsAlgebraicSpace B S hS X)
    (q : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) (hq : IsSeparated B S hS q)
    {V : BigFppfOver B S hS} (v : V ⟶ Z)
    (hvo : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map v))
    (hvq : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map v))
    (hvdense : schemeTheoreticImageSubfunctor B S hS (yoneda.map v) = ⊤)
    (vp : ∀ i, V ⟶ preimageObj B S hS Z g W i)
    (hvp : ∀ i, vp i ≫ preimageObjι B S hS Z g W i = v)
    (φ : ∀ i, (yoneda.obj (preimageObj B S hS Z g W i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X)
    (hagree : ∀ i i', yoneda.map (vp i) ≫ φ i = yoneda.map (vp i') ≫ φ i')
    (T : BigFppfOver B S hS) (i i' : Fin n) (a : T ⟶ preimageObj B S hS Z g W i)
    (a' : T ⟶ preimageObj B S hS Z g W i')
    (hcomp : a ≫ unionPreimageIncl B S hS Z g W i =
      a' ≫ unionPreimageIncl B S hS Z g W i') :
    yoneda.map a ≫ φ i = yoneda.map a' ≫ φ i' := by
  have hZ : a ≫ preimageObjι B S hS Z g W i = a' ≫ preimageObjι B S hS Z g W i' := by
    rw [← unionPreimageIncl_comp_unionPreimageObjι B S hS Z g W i,
      ← unionPreimageIncl_comp_unionPreimageObjι B S hS Z g W i', ← Category.assoc,
      ← Category.assoc, hcomp]
  obtain ⟨b, hbL, hbR⟩ := exists_factor_overlapObj B S hS Z g W i i' a a' hZ
  calc yoneda.map a ≫ φ i
      = yoneda.map b ≫ yoneda.map (overlapInclLeft B S hS Z g W i i') ≫ φ i := by
        rw [← hbL, Functor.map_comp, Category.assoc]
    _ = yoneda.map b ≫ yoneda.map (overlapInclRight B S hS Z g W i i') ≫ φ i' := by
        rw [eq_comp_overlapIncl_of_eq_on_dense B S hS Z g W hX q hq v hvo hvq hvdense vp hvp φ
          hagree i i']
    _ = yoneda.map a' ≫ φ i' := by rw [← hbR, Functor.map_comp, Category.assoc]

/-- Let `X` be separated over `S`, and `v : V ⟶ Z` a quasi-compact open immersion with
scheme-theoretically dense image that is contained in every `gᵢ⁻¹(W)`. Morphisms from the `gᵢ⁻¹(W)`
to `X` that agree on `V` come from a unique morphism on the union. -/
theorem existsUnique_glueHom_unionPreimageObj_of_eq_on_dense (hX : IsAlgebraicSpace B S hS X)
    (q : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) (hq : IsSeparated B S hS q)
    {V : BigFppfOver B S hS} (v : V ⟶ Z)
    (hvo : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map v))
    (hvq : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map v))
    (hvdense : schemeTheoreticImageSubfunctor B S hS (yoneda.map v) = ⊤)
    (vp : ∀ i, V ⟶ preimageObj B S hS Z g W i)
    (hvp : ∀ i, vp i ≫ preimageObjι B S hS Z g W i = v)
    (φ : ∀ i, (yoneda.obj (preimageObj B S hS Z g W i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X)
    (hagree : ∀ i i', yoneda.map (vp i) ≫ φ i = yoneda.map (vp i') ≫ φ i') :
    ∃! ψ : (yoneda.obj (unionPreimageObj B S hS Z g W) :
        (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X,
      ∀ i, yoneda.map (unionPreimageIncl B S hS Z g W i) ≫ ψ = φ i := by
  obtain ⟨ψ, hψ, huniq⟩ := glueHom_unionPreimageObj B S hS Z g W hX (fun i ↦ φ i.down)
    (fun T i i' a a' hc ↦ agree_unionPreimageIncl_of_eq_on_dense B S hS Z g W hX q hq v hvo
      hvq hvdense vp hvp φ hagree T i.down i'.down a a' hc)
  exact ⟨ψ, fun i ↦ hψ ⟨i⟩, fun ψ' hψ' ↦ huniq ψ' fun i ↦ hψ' i.down⟩

/-- Let `X` be separated over `S`, and `v : V ⟶ Z` a quasi-compact, scheme-theoretically dominant
open immersion whose image is contained in every `gᵢ⁻¹(W)`. Morphisms from the `gᵢ⁻¹(W)` to `X` that
agree on `V` come from a unique morphism on the union. -/
theorem existsUnique_glueHom_unionPreimageObj_of_eq_on_dominant (hX : IsAlgebraicSpace B S hS X)
    (q : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) (hq : IsSeparated B S hS q)
    {V : BigFppfOver B S hS} (v : V ⟶ Z)
    (hvo : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map v))
    (hvq : AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map v))
    (hvdom : IsSchemeTheoreticallyDominant ((BigFppfOver.toScheme B S hS).map v))
    (vp : ∀ i, V ⟶ preimageObj B S hS Z g W i)
    (hvp : ∀ i, vp i ≫ preimageObjι B S hS Z g W i = v)
    (φ : ∀ i, (yoneda.obj (preimageObj B S hS Z g W i) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X)
    (hagree : ∀ i i', yoneda.map (vp i) ≫ φ i = yoneda.map (vp i') ≫ φ i') :
    ∃! ψ : (yoneda.obj (unionPreimageObj B S hS Z g W) :
        (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⟶ X,
      ∀ i, yoneda.map (unionPreimageIncl B S hS Z g W i) ≫ ψ = φ i :=
  existsUnique_glueHom_unionPreimageObj_of_eq_on_dense B S hS Z g W hX q hq v hvo hvq
    (schemeTheoreticImageSubfunctor_eq_top_of_isSchemeTheoreticallyDominant B S hS v hvdom)
    vp hvp φ hagree

end UnionPreimage

end AlgebraicGeometry.Space

end
