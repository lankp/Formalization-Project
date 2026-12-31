/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionChartLocalFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections

/-!
# Base change of étale charts along a closed immersion is locally full

## Main results

* `AlgebraicGeometry.comp_retraction_eq_of_range_subset`: if `p` is a retraction of the open
  immersion `d` and the range of `r` lies in that of `d`, then `r ≫ p ≫ d = r`.
* `AlgebraicGeometry.functorPushforward_imageSieve_mem`: if the image sieve of `f` contains `a` with
  `F.map a` an isomorphism, then its image under `F` is a covering sieve.
* `AlgebraicGeometry.Space.exists_hom_of_toScheme_fac`: a factorization of morphisms of schemes over
  `S` is one in the site.
* `AlgebraicGeometry.Space.exists_isIso_smallBaseChange_map_of_isClosedImmersion`: a morphism
  between the base changes of `U` and `V` along a closed immersion comes from a morphism `W ⟶ V`,
  for a chart `W ⟶ U` with the same base change.
* `AlgebraicGeometry.Space.smallBaseChange_isLocallyFull_of_isClosedImmersion`: the base change of
  étale charts along a closed immersion is locally full.

## References

* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace AlgebraicGeometry

/-! ### Preliminaries on schemes and on sieves -/

/-- If `p` is a retraction of the open immersion `d` and the range of `r` lies in that of `d`, then
`r ≫ p ≫ d = r`. -/
lemma comp_retraction_eq_of_range_subset {A A' C : Scheme.{u}}
    (d : A ⟶ A') (p : A' ⟶ A) (r : C ⟶ A') [IsOpenImmersion d]
    (hdp : d ≫ p = 𝟙 A) (hr : Set.range r ⊆ Set.range d) :
    r ≫ p ≫ d = r := by
  rw [← IsOpenImmersion.lift_fac d r hr, Category.assoc, reassoc_of% hdp]

/-- If the image sieve of `f` contains `a` with `F.map a` an isomorphism, then its image under `F`
is a covering sieve. -/
lemma functorPushforward_imageSieve_mem {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (K : GrothendieckTopology D)
    {U V W : C} (f : F.obj U ⟶ F.obj V) (a : W ⟶ U)
    (ha : (F.imageSieve f).arrows a) [IsIso (F.map a)] :
    (F.imageSieve f).functorPushforward F ∈ K (F.obj U) := by
  have htop : (F.imageSieve f).functorPushforward F = ⊤ := by
    rw [← Sieve.id_mem_iff_eq_top]
    have h₁ := Sieve.image_mem_functorPushforward F (F.imageSieve f) ha
    have h₂ := ((F.imageSieve f).functorPushforward F).downward_closed h₁ (inv (F.map a))
    rwa [IsIso.inv_hom_id] at h₂
  rw [htop]
  exact K.top_mem _

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Lifting a morphism of schemes to the site -/

/-- A factorization of morphisms of schemes over `S` is one in the site. -/
lemma exists_hom_of_toScheme_fac {A C D : BigFppfOver B S hS} (p : D ⟶ A) (g : C ⟶ A)
    (t : (BigFppfOver.toScheme B S hS).obj C ⟶ (BigFppfOver.toScheme B S hS).obj D)
    (ht : t ≫ (BigFppfOver.toScheme B S hS).map p = (BigFppfOver.toScheme B S hS).map g) :
    ∃ s : C ⟶ D, s ≫ p = g := by
  obtain ⟨v, hv⟩ := B.inclusion.map_surjective (X := C.left) (Y := D.left) t
  have hDhom : B.inclusion.map D.hom =
      (BigFppfOver.toScheme B S hS).map p ≫ B.inclusion.map A.hom := by
    change B.inclusion.map D.hom = B.inclusion.map p.left ≫ B.inclusion.map A.hom
    rw [← Functor.map_comp, Over.w p]
  have hChom : (BigFppfOver.toScheme B S hS).map g ≫ B.inclusion.map A.hom =
      B.inclusion.map C.hom := by
    change B.inclusion.map g.left ≫ B.inclusion.map A.hom = B.inclusion.map C.hom
    rw [← Functor.map_comp, Over.w g]
  have hw : v ≫ D.hom = C.hom := by
    refine B.inclusion.map_injective ?_
    rw [Functor.map_comp, hv, hDhom, ← Category.assoc, ht, hChom]
  refine ⟨Over.homMk v hw, Over.OverMorphism.ext ?_⟩
  change v ≫ p.left = g.left
  refine B.inclusion.map_injective ?_
  rwa [Functor.map_comp, hv]

/-! ### Étale neighbourhoods along a closed immersion -/

variable {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hrep : yoneda.relativelyRepresentable i.hom)

/-- Two morphisms to the base change of a chart `M` are equal if their projections to `M` are. -/
private lemma hom_ext_smallBaseChange {T : SmallEtale B S hS Z.1} {M : SmallEtale B S hS X.1}
    {a b : T ⟶ (smallBaseChange B S hS i hrep).obj M}
    (h : a.hom.left ≫ hrep.snd M.1.hom = b.hom.left ≫ hrep.snd M.1.hom) : a = b :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hrep.hom_ext
    ((CostructuredArrow.w a.hom).trans (CostructuredArrow.w b.hom).symm) h))

/-- The projection to `M` of a morphism to its base change is a morphism over `X`. -/
private lemma smallBaseChange_hom_w {T : SmallEtale B S hS Z.1} {M : SmallEtale B S hS X.1}
    (a : T ⟶ (smallBaseChange B S hS i hrep).obj M) :
    T.1.hom ≫ i.hom = yoneda.map (a.hom.left ≫ hrep.snd M.1.hom) ≫ M.1.hom := by
  have ha : yoneda.map a.hom.left ≫ hrep.fst M.1.hom = T.1.hom := CostructuredArrow.w a.hom
  exact ((congrArg (· ≫ i.hom) ha).symm.trans (Category.assoc _ _ _)).trans
    ((congrArg (yoneda.map a.hom.left ≫ ·) (hrep.w M.1.hom)).trans
      ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ M.1.hom) (yoneda.map_comp _ _).symm)))

/-- A morphism to `M` over `X` lifts to the base change of `M`. -/
private lemma exists_hom_smallBaseChange {T : SmallEtale B S hS Z.1} {M : SmallEtale B S hS X.1}
    (γ : T.1.left ⟶ M.1.left) (h : T.1.hom ≫ i.hom = yoneda.map γ ≫ M.1.hom) :
    ∃ a : T ⟶ (smallBaseChange B S hS i hrep).obj M, a.hom.left ≫ hrep.snd M.1.hom = γ :=
  ⟨ObjectProperty.homMk (CostructuredArrow.homMk (hrep.lift T.1.hom γ h) (hrep.lift_fst _ _ h)),
    hrep.lift_snd _ _ h⟩

/-- The product of two étale charts of `X`. -/
private lemma exists_chart_prod (U U' : SmallEtale B S hS X.1) :
    ∃ (M : SmallEtale B S hS X.1) (p : M ⟶ U) (q : M ⟶ U'),
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map p.hom.left) ∧
      ∀ {T : BigFppfOver B S hS} (a : T ⟶ U.1.left) (b : T ⟶ U'.1.left),
        yoneda.map a ≫ U.1.hom = yoneda.map b ≫ U'.1.hom →
          ∃ γ : T ⟶ M.1.left, γ ≫ p.hom.left = a ∧ γ ≫ q.hom.left = b := by
  let h := U.property.rep
  let p : h.pullback U'.1.hom ⟶ U.1.left := h.fst' U'.1.hom
  have hp : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map p) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (h.isPullback' U'.1.hom).flip U'.property
  have hpe : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map p) :=
    (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      @AlgebraicGeometry.Etale.{u} p).1 hp
  let M : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk (yoneda.map p ≫ U.1.hom),
    etale_comp_of_scheme B S hS p U.1.hom hpe U.property⟩
  exact ⟨M, ObjectProperty.homMk (CostructuredArrow.homMk p rfl),
    ObjectProperty.homMk (CostructuredArrow.homMk (h.snd U'.1.hom)
      (h.isPullback' U'.1.hom).w.symm), hpe,
    fun a b hab ↦ ⟨h.lift' a b hab, h.lift'_fst _ _ _, h.lift'_snd _ _ _⟩⟩

/-- An open subscheme of an étale chart is an étale chart. -/
private lemma exists_chart_of_opens (M : SmallEtale B S hS X.1)
    (O : ((BigFppfOver.toScheme B S hS).obj M.1.left).Opens) :
    ∃ (W : SmallEtale B S hS X.1) (k : W ⟶ M),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map k.hom.left) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map k.hom.left) = (O : Set _) := by
  let ι := openSiteObjectHom B S hS M.1.left O
  have hι : (BigFppfOver.toScheme B S hS).map ι = O.ι := map_openSiteObjectHom B S hS M.1.left O
  have hopen : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map ι) := by
    rw [hι]
    exact inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion O.ι)
  have hetale : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map ι) := inferInstance
  refine ⟨⟨CostructuredArrow.mk (yoneda.map ι ≫ M.1.hom),
      etale_comp_of_scheme B S hS ι M.1.hom hetale M.property⟩,
    ObjectProperty.homMk (CostructuredArrow.homMk ι rfl), hopen, ?_⟩
  change Set.range ((BigFppfOver.toScheme B S hS).map ι) = _
  rw [hι]
  exact Scheme.Opens.range_ι O

/-- The projection of a morphism into the base change of a chart, composed with the base change of a
morphism of charts. -/
private lemma smallBaseChange_comp_map_snd {T : SmallEtale B S hS Z.1} {W M : SmallEtale B S hS X.1}
    (a : T ⟶ (smallBaseChange B S hS i hrep).obj W) (k : W ⟶ M) :
    (a ≫ (smallBaseChange B S hS i hrep).map k).hom.left ≫ hrep.snd M.1.hom =
      (a.hom.left ≫ hrep.snd W.1.hom) ≫ k.hom.left :=
  (Category.assoc _ _ _).trans ((congrArg (a.hom.left ≫ ·)
    (smallBaseChange_map_snd B S hS i hrep k)).trans (Category.assoc _ _ _).symm)

/-- The projection of a section of the base change of an étale morphism of charts extends to an open
subscheme with that preimage. -/
private lemma exists_chart_of_section
    (hclosed : ∀ {A : BigFppfOver B S hS} (g : yoneda.obj A ⟶ X.1),
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (hrep.snd g)))
    {M U : SmallEtale B S hS X.1} (p : M ⟶ U)
    (hp : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map p.hom.left))
    (d : (smallBaseChange B S hS i hrep).obj U ⟶ (smallBaseChange B S hS i hrep).obj M)
    (hd : d ≫ (smallBaseChange B S hS i hrep).map p = 𝟙 _) :
    ∃ (W : SmallEtale B S hS X.1) (k : W ⟶ M),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map k.hom.left) ∧
      Set.range ((BigFppfOver.toScheme B S hS).map (d.hom.left ≫ hrep.snd M.1.hom)) ⊆
        Set.range ((BigFppfOver.toScheme B S hS).map k.hom.left) ∧
      (smallBaseChange B S hS i hrep).map k ≫ (smallBaseChange B S hS i hrep).map p ≫ d =
        (smallBaseChange B S hS i hrep).map k := by
  let G := BigFppfOver.toScheme B S hS
  let r := ((smallBaseChange B S hS i hrep).map p).hom.left
  have hr : AlgebraicGeometry.Etale (G.map r) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (representablePullbackMap_isPullback_scheme B S hS i hrep p).flip hp
  have hdr : G.map d.hom.left ≫ G.map r = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg (fun a ↦ G.map a.hom.left) hd
  have hdo : _root_.AlgebraicGeometry.IsOpenImmersion (G.map d.hom.left) :=
    Unramified.section_isOpenImmersion (G.map r) (G.map d.hom.left) hdr
  have := hclosed M.1.hom
  obtain ⟨O, hO⟩ := exists_open_extension_of_closedImmersion (G.map (hrep.snd M.1.hom))
    (G.map d.hom.left).opensRange
  obtain ⟨W, k, hk, hkO⟩ := exists_chart_of_opens B S hS M O
  refine ⟨W, k, hk, ?_, hom_ext_smallBaseChange B S hS i hrep (congrArg (· ≫ _) ?_)⟩
  · rw [hkO]
    rintro _ ⟨w, rfl⟩
    exact (congrArg (fun a ↦ a w ∈ (O : Set _)) (G.map_comp d.hom.left (hrep.snd M.1.hom))).mpr
      (hO.ge (show G.map d.hom.left w ∈ (G.map d.hom.left).opensRange from ⟨w, rfl⟩))
  · refine G.map_injective (comp_retraction_eq_of_range_subset (G.map d.hom.left) (G.map r)
      (G.map ((smallBaseChange B S hS i hrep).map k).hom.left) hdr ?_)
    rintro _ ⟨w, rfl⟩
    refine hO.le (show G.map (hrep.snd M.1.hom) _ ∈ (O : Set _) from hkO ▸ ?_)
    exact ⟨G.map (hrep.snd W.1.hom) w, (congrArg (fun a ↦ G.map a w)
      (smallBaseChange_map_snd B S hS i hrep k)).symm⟩

/-- A section of the base change of an étale morphism `M ⟶ U` of charts comes from a chart
`W ⟶ M` whose base change is that of `U`. -/
private lemma exists_isIso_smallBaseChange_map_comp
    (hclosed : ∀ {A : BigFppfOver B S hS} (g : yoneda.obj A ⟶ X.1),
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (hrep.snd g)))
    {M U : SmallEtale B S hS X.1} (p : M ⟶ U)
    (hp : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map p.hom.left))
    (d : (smallBaseChange B S hS i hrep).obj U ⟶ (smallBaseChange B S hS i hrep).obj M)
    (hd : d ≫ (smallBaseChange B S hS i hrep).map p = 𝟙 _) :
    ∃ (W : SmallEtale B S hS X.1) (k : W ⟶ M),
      IsIso ((smallBaseChange B S hS i hrep).map (k ≫ p)) ∧
        (smallBaseChange B S hS i hrep).map (k ≫ p) ≫ d =
          (smallBaseChange B S hS i hrep).map k := by
  obtain ⟨W, k, hk, hdk, hkd⟩ := exists_chart_of_section B S hS i hrep hclosed p hp d hd
  have hmono : Mono k.hom.left :=
    (BigFppfOver.toScheme B S hS).mono_of_mono_map (IsOpenImmersion.mono _)
  obtain ⟨σ, hσ⟩ := exists_hom_of_toScheme_fac B S hS k.hom.left (d.hom.left ≫ hrep.snd M.1.hom)
    (IsOpenImmersion.lift _ _ hdk) (IsOpenImmersion.lift_fac _ _ _)
  have hkw : yoneda.map k.hom.left ≫ M.1.hom = W.1.hom := CostructuredArrow.w k.hom
  obtain ⟨e, he⟩ := exists_hom_smallBaseChange B S hS i hrep
    (T := (smallBaseChange B S hS i hrep).obj U) (M := W) σ (by
      rw [smallBaseChange_hom_w B S hS i hrep d, ← hσ, Functor.map_comp, Category.assoc, hkw])
  have hek : e ≫ (smallBaseChange B S hS i hrep).map k = d := by
    exact hom_ext_smallBaseChange B S hS i hrep
      ((smallBaseChange_comp_map_snd B S hS i hrep e k).trans
        ((congrArg (· ≫ k.hom.left) he).trans hσ))
  refine ⟨W, k, ⟨e, ?_, ?_⟩, by rw [Functor.map_comp, Category.assoc, hkd]⟩
  · refine hom_ext_smallBaseChange B S hS i hrep ((cancel_mono k.hom.left).1 ?_)
    have h : ((smallBaseChange B S hS i hrep).map (k ≫ p) ≫ e) ≫
        (smallBaseChange B S hS i hrep).map k = 𝟙 _ ≫ (smallBaseChange B S hS i hrep).map k := by
      rw [Category.assoc, hek, Functor.map_comp, Category.assoc, hkd, Category.id_comp]
    exact (smallBaseChange_comp_map_snd B S hS i hrep _ k).symm.trans
      ((congrArg (fun a : (smallBaseChange B S hS i hrep).obj W ⟶
        (smallBaseChange B S hS i hrep).obj M ↦ a.hom.left ≫ hrep.snd M.1.hom) h).trans
          (smallBaseChange_comp_map_snd B S hS i hrep _ k))
  · rw [Functor.map_comp, ← Category.assoc, hek, hd]

/-- Every morphism between base changes of charts along a closed immersion lifts to an étale chart
with the same base change. -/
private lemma exists_isIso_smallBaseChange_map_aux
    (hclosed : ∀ {A : BigFppfOver B S hS} (g : yoneda.obj A ⟶ X.1),
      AlgebraicGeometry.IsClosedImmersion
        ((BigFppfOver.toScheme B S hS).map (hrep.snd g)))
    (U U' : SmallEtale B S hS X.1)
    (φ : (smallBaseChange B S hS i hrep).obj U ⟶ (smallBaseChange B S hS i hrep).obj U') :
    ∃ (W : SmallEtale B S hS X.1) (a : W ⟶ U),
      IsIso ((smallBaseChange B S hS i hrep).map a) ∧
        ((smallBaseChange B S hS i hrep).imageSieve φ).arrows a := by
  obtain ⟨M, p, q, hp, hM⟩ := exists_chart_prod B S hS U U'
  obtain ⟨γ, hγp, hγq⟩ := hM (hrep.snd U.1.hom) (φ.hom.left ≫ hrep.snd U'.1.hom)
    ((hrep.w U.1.hom).symm.trans (smallBaseChange_hom_w B S hS i hrep φ))
  have hpw : yoneda.map p.hom.left ≫ U.1.hom = M.1.hom := CostructuredArrow.w p.hom
  obtain ⟨d, hd⟩ := exists_hom_smallBaseChange B S hS i hrep
    (T := (smallBaseChange B S hS i hrep).obj U) (M := M) γ
    ((hrep.w U.1.hom).trans ((congrArg (fun a ↦ yoneda.map a ≫ U.1.hom) hγp).symm.trans
      ((congrArg (· ≫ U.1.hom) (yoneda.map_comp _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (yoneda.map γ ≫ ·) hpw)))))
  have hdsnd {V : SmallEtale B S hS X.1} (k : M ⟶ V) :
      (d ≫ (smallBaseChange B S hS i hrep).map k).hom.left ≫ hrep.snd V.1.hom =
        γ ≫ k.hom.left :=
    (smallBaseChange_comp_map_snd B S hS i hrep d k).trans (congrArg (· ≫ k.hom.left) hd)
  obtain ⟨W, k, hiso, hk⟩ := exists_isIso_smallBaseChange_map_comp B S hS i hrep hclosed p hp d
    (hom_ext_smallBaseChange B S hS i hrep ((hdsnd p).trans (hγp.trans (Category.id_comp _).symm)))
  refine ⟨W, k ≫ p, hiso, k ≫ q, ?_⟩
  rw [Functor.map_comp, ← hk, Category.assoc]
  exact congrArg _ (hom_ext_smallBaseChange B S hS i hrep ((hdsnd q).trans hγq))

/-- A morphism between the base changes of `U` and `V` along a closed immersion comes from a
morphism `W ⟶ V`, for a chart `W ⟶ U` with the same base change. -/
@[stacks 04FV "for algebraic spaces"]
theorem exists_isIso_smallBaseChange_map_of_isClosedImmersion
    {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (U U' : SmallEtale B S hS X.1)
    (φ : (smallBaseChange B S hS i hi.rep).obj U ⟶ (smallBaseChange B S hS i hi.rep).obj U') :
    ∃ (W : SmallEtale B S hS X.1) (a : W ⟶ U),
      IsIso ((smallBaseChange B S hS i hi.rep).map a) ∧
        ((smallBaseChange B S hS i hi.rep).imageSieve φ).arrows a :=
  exists_isIso_smallBaseChange_map_aux B S hS i hi.rep (fun g ↦ hi.property_snd g) U U' φ

/-! ### Local fullness -/

/-- The base change of étale charts along a closed immersion is locally full. -/
@[stacks 04E5 "part (1), local fullness of base change on scheme charts"]
theorem smallBaseChange_isLocallyFull_of_isClosedImmersion
    {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    (smallBaseChange B S hS i hi.rep).IsLocallyFull (SmallEtale.topology B S hS Z.1) := by
  refine ⟨fun {U U'} φ ↦ ?_⟩
  obtain ⟨W, a, _, ha⟩ :=
    exists_isIso_smallBaseChange_map_of_isClosedImmersion B S hS i hi U U' φ
  exact functorPushforward_imageSieve_mem (smallBaseChange B S hS i hi.rep)
    (SmallEtale.topology B S hS Z.1) φ a ha

end Space

end AlgebraicGeometry

end
