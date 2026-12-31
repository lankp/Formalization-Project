/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Étale atlases by objects of the site

Surjective étale morphisms from an object of the big fppf site to an algebraic space, their kernel
pairs, and morphisms of finite presentation read on them.

## Main results

* `AlgebraicGeometry.Space.exists_hom_of_equalizes_atlas`,
  `AlgebraicGeometry.Space.hom_ext_of_surjective_etale_atlas`: morphisms out of an algebraic space
  are those out of an atlas that equalize its kernel pair.
* `AlgebraicGeometry.Space.exists_affine_finitePresentation_chart`: a morphism of finite
  presentation has an affine atlas of finite presentation over one of the target.

## References

* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 03XM](https://stacks.math.columbia.edu/tag/03XM)
* [Stacks Project, Tag 03XQ](https://stacks.math.columbia.edu/tag/03XQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange
  isMultiplicative_presheaf_etale isMultiplicative_presheaf_surjective

attribute [local simp] pullback.lift_fst pullback.lift_snd
  pullback.lift_fst_assoc pullback.lift_snd_assoc

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact algebraic space has a surjective étale morphism from an affine object of the
site. -/
theorem exists_affine_etale_atlas {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hXqc : IsQuasiCompactSpace B S hS X) :
    ∃ (U : BigAffineFppf B S hS) (p : yoneda.obj U.obj ⟶ X),
      representableSurjective B S hS p ∧ representableEtale B S hS p :=
  let ⟨U, p, hU, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X hX).mp hXqc
  ⟨⟨U, hU⟩, p, hs, presheaf_etale_of_isEtale B S hS he⟩

/-- Two morphisms from an algebraic space to a sheaf agree if they agree on an étale atlas. -/
theorem hom_ext_of_surjective_etale_atlas
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    {U : BigFppfOver B S hS} (p : yoneda.obj U ⟶ F)
    (hp : representableSurjective B S hS p)
    (he : representableEtale B S hS p)
    (f g : F ⟶ G) (hfg : p ≫ f = p ≫ g) : f = g := by
  let K := atlasKernelPair B S hS p hF.diagonal_representable
  obtain ⟨hR, hU, ⟨hc⟩⟩ := isCoequalizer_of_surjectiveEtale
    B S hS p K.s K.t K.kernelPair hF hp he
  let pp : (⟨yoneda.obj U, hU⟩ : Sheaf _ (Type u)) ⟶ ⟨F, hF.isSheaf⟩ := ⟨p⟩
  let ff : (⟨F, hF.isSheaf⟩ : Sheaf _ (Type u)) ⟶ ⟨G, hG⟩ := ⟨f⟩
  let gg : (⟨F, hF.isSheaf⟩ : Sheaf _ (Type u)) ⟶ ⟨G, hG⟩ := ⟨g⟩
  have : Epi pp := epi_of_isColimit_cofork hc
  have hh : pp ≫ ff = pp ≫ gg := Sheaf.hom_ext hfg
  exact congrArg (fun k : (⟨F, hF.isSheaf⟩ : Sheaf _ (Type u)) ⟶ ⟨G, hG⟩ ↦ k.hom)
    ((cancel_epi pp).mp hh)

/-- Let `U` be an affine étale atlas of `X` and `f : Y ⟶ X` of finite presentation. Then `Y` has an
affine étale atlas that is of finite presentation over `U`. -/
theorem exists_affine_finitePresentation_chart
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (f : Y ⟶ X) (hf : IsFinitePresentation B S hS f)
    (U : BigAffineFppf B S hS) (p : yoneda.obj U.obj ⟶ X)
    (hs : representableSurjective B S hS p)
    (he : representableEtale B S hS p) :
    ∃ (W : BigAffineFppf B S hS) (q : yoneda.obj W.obj ⟶ Y) (g : W.obj ⟶ U.obj),
      representableSurjective B S hS q ∧
      representableEtale B S hS q ∧
      yoneda.map g ≫ p = q ≫ f ∧
      AlgebraicGeometry.FinitePresentation
          ((BigFppfOver.toScheme B S hS).map g) := by
  have hU := isAlgebraicSpace_yoneda B S hS U.obj
  have hV := isAlgebraicSpace_pullback B S hS p f hU hY hX
  have hVqc := hf.2.1 (yoneda.obj U.obj) hU
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS U.obj U.property) p
  obtain ⟨W, q, hqs, hqe⟩ := exists_affine_etale_atlas B S hS hV hVqc
  let g := yoneda.preimage (q ≫ pullback.fst p f)
  have hqes : representableEtale B S hS (q ≫ pullback.snd p f) :=
    MorphismProperty.comp_mem _ _ _ hqe
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback p f) he)
  have hw : yoneda.map g ≫ p = (q ≫ pullback.snd p f) ≫ f := by
    simp [g, Category.assoc, pullback.condition]
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj W.obj) := W.property
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.obj) := U.property
  exact ⟨W, q ≫ pullback.snd p f, g, MorphismProperty.comp_mem _ _ _ hqs
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback p f) hs), hqes, hw,
    hf.1 W.obj U.obj _ p g hqes he hw, inferInstance, inferInstance⟩

/-- The kernel pair of a morphism from an affine object to a quasi-separated algebraic space is
quasi-compact. -/
theorem compactSpace_atlasKernelPair
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (W : BigAffineFppf B S hS) (w : yoneda.obj W.obj ⟶ Y) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj
      (atlasKernelPair B S hS w hY.diagonal_representable).R) := by
  let K := atlasKernelPair B S hS w hY.diagonal_representable
  have hW := isAlgebraicSpace_yoneda B S hS W.obj
  have hWqc := isQuasiCompactSpace_yoneda_of_isAffine B S hS W.obj W.property
  have hKqc :=
    isQuasiCompactSpace_pullback
      B S hS w w hW hY hWqc hWqc hYqs
  exact compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
    (U := K.R) (isQuasiCompactSpace_of_iso B S hS K.kernelPair.isoPullback.symm hKqc)

/-- The kernel pair of a morphism from an object `W` of the site to an algebraic space is a
subscheme of `W × W`. -/
theorem mono_lift_atlasKernelPair {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (W : BigFppfOver B S hS) (w : yoneda.obj W ⟶ Y) :
    Mono (pullback.lift
      ((BigFppfOver.toScheme B S hS).map (atlasKernelPair B S hS w hY.diagonal_representable).s)
      ((BigFppfOver.toScheme B S hS).map (atlasKernelPair B S hS w hY.diagonal_representable).t)
      (by simp) : _ ⟶ pullback (terminal.from _) (terminal.from _)) := by
  let K := atlasKernelPair B S hS w hY.diagonal_representable
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  let r := (isEquivalenceRelation_of_isPullback B S hS w
    K.s K.t K.kernelPair).nonempty_equivalenceRelation.some
  refine ⟨fun {T} a b hab ↦ ?_⟩
  let a₁ : T ⟶ (F.obj K.R).left := a
  let b₁ : T ⟶ (F.obj K.R).left := b
  have hs : a₁ ≫ (F.map K.s).left = b₁ ≫ (F.map K.s).left := by
    have h := hab =≫ pullback.fst _ _
    rwa [Category.assoc, Category.assoc, pullback.lift_fst] at h
  have ht : a₁ ≫ (F.map K.t).left = b₁ ≫ (F.map K.t).left := by
    have h := hab =≫ pullback.snd _ _
    rwa [Category.assoc, Category.assoc, pullback.lift_snd] at h
  have hb : a₁ ≫ (F.obj K.R).hom = b₁ ≫ (F.obj K.R).hom := by
    rw [← Over.w (F.map K.s), reassoc_of% hs]
  exact congrArg (fun t ↦ t.left) (r.right_cancellation
    (Over.homMk a₁ : Over.mk (a₁ ≫ (F.obj K.R).hom) ⟶ F.obj K.R) (Over.homMk b₁ hb.symm)
    (Over.OverMorphism.ext hs) (Over.OverMorphism.ext ht))

/-- The kernel pair of a morphism from an affine object to an algebraic space is separated. -/
theorem isSeparated_atlasKernelPair
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y)
    (W : BigAffineFppf B S hS) (w : yoneda.obj W.obj ⟶ Y) :
    Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj
      (atlasKernelPair B S hS w hY.diagonal_representable).R) := by
  have := mono_lift_atlasKernelPair B S hS hY W.obj w
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj W.obj) := W.property
  refine ⟨?_⟩
  rw [← terminal.comp_from (pullback.lift
    ((BigFppfOver.toScheme B S hS).map (atlasKernelPair B S hS w hY.diagonal_representable).s)
    ((BigFppfOver.toScheme B S hS).map (atlasKernelPair B S hS w hY.diagonal_representable).t)
    (by simp) ≫ pullback.fst (terminal.from _) (terminal.from _)), Category.assoc]
  infer_instance

/-- The first projection of the kernel pair of an affine étale chart of a quasi-separated algebraic
space is of finite presentation. -/
theorem finitePresentation_atlasKernelPair_s
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (W : BigAffineFppf B S hS) (w : yoneda.obj W.obj ⟶ Y)
    (hw : representableEtale B S hS w) :
    AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map
      (atlasKernelPair B S hS w hY.diagonal_representable).s) := by
  let K := atlasKernelPair B S hS w hY.diagonal_representable
  let Q := BigFppfOver.toScheme B S hS
  have : Etale (Q.map K.s) := hw.property w (yoneda.map K.t)
    K.s K.kernelPair.flip
  have : IsAffine (Q.obj W.obj) := W.property
  have : CompactSpace (Q.obj K.R) := compactSpace_atlasKernelPair B S hS hY hYqs W w
  have : Scheme.IsSeparated (Q.obj K.R) := isSeparated_atlasKernelPair B S hS hY W w
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A quasi-separated scheme is a quasi-separated algebraic space. -/
theorem isAbsolutelyQuasiSeparated_yoneda_of_quasiSeparatedSpace (W : BigFppfOver B S hS)
    (hW : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj W)) :
    IsAbsolutelyQuasiSeparated B S hS (yoneda.obj W) :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj W)
    ⟨W, hW, ⟨Functor.RepresentableBy.yoneda W⟩⟩

/-- Let `U ⟶ X` be étale, `X` quasi-separated and `W ⟶ U` locally of finite presentation with `W`
quasi-compact and quasi-separated. Then `W ⟶ X` is of finite presentation. -/
theorem isFinitePresentation_of_scheme_chart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X)
    (W U : BigFppfOver B S hS)
    (hWqc : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (hWqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj W))
    (g : W ⟶ U) (p : yoneda.obj U ⟶ X)
    (hp : representableEtale B S hS p)
    (hg : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g)) :
    IsFinitePresentation B S hS (yoneda.map g ≫ p) := by
  have hW := isAlgebraicSpace_yoneda B S hS W
  refine ⟨?_, ?_, ?_⟩
  · apply (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _
      AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
      hW hX _).mpr
    exact ⟨W, U, 𝟙 _, p, g,
      MorphismProperty.id_mem _ _, hp, MorphismProperty.id_mem _ _, by simp, hg⟩
  · exact isQuasiCompact_of_isQuasiCompactSpace
      B S hS hX hXqs
      (isQuasiCompactSpace_yoneda_obj B S hS (U := W) hWqc) _
  · exact isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source
      B S hS hW (isAbsolutelyQuasiSeparated_yoneda_of_quasiSeparatedSpace B S hS W hWqs) _

/-- A scheme of finite presentation over an object of the site is an object of the site. -/
theorem exists_site_model_of_finitePresentation
    (T : BigFppfOver B S hS)
    (X : Over ((BigFppfOver.toScheme B S hS).obj T))
    (hf : AlgebraicGeometry.FinitePresentation X.hom) :
    ∃ (U : BigFppfOver B S hS) (g : U ⟶ T),
      AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map g) ∧
      Nonempty (X ≅ Over.mk ((BigFppfOver.toScheme B S hS).map g)) := by
  have : LocallyOfFinitePresentation X.hom := hf.1
  have : QuasiCompact X.hom := hf.2.1
  have hX : B.Contains X.left := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    X.hom T.left.property
  let U : BigFppfOver B S hS :=
    Over.mk (⟨X.hom ≫ T.hom.hom⟩ : B.obj hX ⟶ B.obj hS)
  let g : U ⟶ T := Over.homMk (⟨X.hom⟩ : B.obj hX ⟶ T.left) rfl
  exact ⟨U, g, hf, ⟨Over.isoMk (Iso.refl _) (Category.id_comp _)⟩⟩

/-- A scheme `W'` of finite presentation over `T'` whose base change to `T` is `W` is an object of
the site, and `W` is the fibre product there. -/
theorem exists_site_pullback_model
    {T T' W : BigFppfOver B S hS} (q : T ⟶ T') (g : W ⟶ T)
    (W' : Over ((BigFppfOver.toScheme B S hS).obj T'))
    (hW' : AlgebraicGeometry.FinitePresentation W'.hom)
    (e : Over.mk ((BigFppfOver.toScheme B S hS).map g) ≅
      (Over.pullback ((BigFppfOver.toScheme B S hS).map q)).obj W') :
    ∃ (V : BigFppfOver B S hS) (f : V ⟶ T') (a : W ⟶ V),
      AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map f) ∧
      Nonempty (Over.mk ((BigFppfOver.toScheme B S hS).map f) ≅ W') ∧
      IsPullback a g f q := by
  let Q := BigFppfOver.toScheme B S hS
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  obtain ⟨V, f, hf, ⟨v⟩⟩ := exists_site_model_of_finitePresentation B S hS T' W' hW'
  let d := e ≪≫ (Over.pullback (Q.map q)).mapIso v
  let a₀ := d.hom.left ≫ pullback.fst (Q.map f) (Q.map q)
  have ha₀ : a₀ ≫ Q.map f = Q.map g ≫ Q.map q := by
    simp only [a₀, Category.assoc, pullback.condition]
    simpa only [← Category.assoc, Over.pullback_obj_hom, Over.mk_hom] using
      congrArg (fun t ↦ t ≫ Q.map q) (Over.w d.hom)
  let a₁ : (F.obj W).left ⟶ (F.obj V).left := a₀
  have ha₁ : a₁ ≫ (F.map f).left = (F.map g).left ≫ (F.map q).left := ha₀
  have haS : a₁ ≫ (F.obj V).hom = (F.obj W).hom := by
    rw [← Over.w (F.map f), ← Category.assoc, ha₁, Category.assoc, Over.w (F.map q),
      Over.w (F.map g)]
  let a : W ⟶ V := Over.homMk (⟨a₀⟩ : W.left ⟶ V.left) (B.inclusion.map_injective haS)
  have hcomm : a ≫ f = g ≫ q := Q.map_injective ha₀
  refine ⟨V, f, a, hf, ⟨v.symm⟩, ?_⟩
  apply IsPullback.of_map Q hcomm
  refine (IsPullback.of_hasPullback (Q.map f) (Q.map q)).of_iso'
    ((Over.forget _).mapIso d) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · exact (Category.comp_id (Q.map a)).symm
  · change d.hom.left ≫ pullback.snd (Q.map f) (Q.map q) = Q.map g ≫ 𝟙 _
    simpa only [Category.comp_id, Over.pullback_obj_hom, Over.mk_hom, Q] using Over.w d.hom

/-- A morphism of the site that is of finite presentation as one of algebraic spaces is so as one
of schemes. -/
theorem finitePresentation_of_yoneda
    {U V : BigFppfOver B S hS} (f : U ⟶ V)
    (hf : IsFinitePresentation B S hS (yoneda.map f)) :
    AlgebraicGeometry.FinitePresentation
        ((BigFppfOver.toScheme B S hS).map f) := by
  let Q := BigFppfOver.toScheme B S hS
  refine ⟨hf.1 U V (𝟙 _) (𝟙 _) f (MorphismProperty.id_mem _ _)
    (MorphismProperty.id_mem _ _) (by simp), ?_,
    (isQuasiSeparated_yoneda_map_iff B S hS f).mp hf.2.2⟩
  exact MorphismProperty.of_relative_map (P := MorphismProperty.inverseImage
    (@QuasiCompact.{u} : MorphismProperty Scheme.{u}) Q) (F := yoneda)
    ((presheaf_quasiCompact_iff_isQuasiCompact B S hS
      (Functor.relativelyRepresentable.map yoneda f)).mpr hf.2.1)

/-- A morphism between algebraic spaces of finite presentation over a quasi-compact and
quasi-separated `X` is of finite presentation. -/
theorem isFinitePresentation_of_comp_eq
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hXqc : IsQuasiCompactSpace B S hS X) (hXqs : IsAbsolutelyQuasiSeparated B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) {y : Y ⟶ X} {z : Z ⟶ X}
    (hy : IsFinitePresentation B S hS y) (hz : IsFinitePresentation B S hS z) (f : Y ⟶ Z)
    (hf : f ≫ z = y) : IsFinitePresentation B S hS f := by
  have hYqc := isQuasiCompactSpace_of_isFinitePresentation B S hS y hX hXqc hy
  have hYqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hY hXqs hy.2.2
  have hZqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hXqs hz.2.2
  refine ⟨isLocallyOfFinitePresentation_of_comp B S hS hY hZ hX f z (hf ▸ hy.1) ?_,
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ hZqs hYqc f,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hY hYqs f⟩
  intro U V a b g ha hb hg
  have := hz.1 U V a b g ha hb hg
  infer_instance

/-- Let `f : Y ⟶ Z` be affine. The base change along `f` of an object `V` of the site of finite
presentation over `Z` is an object of the site of finite presentation over `Y`, and affine if `V`
is. -/
theorem exists_site_isPullback {Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) {f : Y ⟶ Z}
    (hf : IsAffineHom B S hS f) {V : BigFppfOver B S hS} {v : yoneda.obj V ⟶ Z}
    (hv : IsFinitePresentation B S hS v) :
    ∃ (V' : BigFppfOver B S hS) (b : V' ⟶ V) (v' : yoneda.obj V' ⟶ Y),
      IsPullback (yoneda.map b) v' v f ∧ IsFinitePresentation B S hS v' ∧
      (IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj V')) := by
  have hr := ((isAffineHom_tfae_of_isAlgebraicSpace B S hS f hY hZ).out 2 1).mp hf
  have hb : IsPullback (hr.1.fst v) (yoneda.map (hr.1.snd v)) f v := hr.1.isPullback v
  refine ⟨hr.1.pullback v, hr.1.snd v, hr.1.fst v, hb.flip, isFinitePresentation_of_isPullback
    B S hS (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS V) hY hZ hb.flip hv,
    fun hV ↦ ?_⟩
  have : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (hr.1.snd v)) :=
    hr.2.property v _ _ hb
  exact isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (hr.1.snd v))

/-- A morphism of the site that is a monomorphism of presheaves is one of schemes. -/
theorem mono_post_of_mono_yoneda
    {A A' : BigFppfOver B S hS} (ρ : A ⟶ A')
    (hρ : Mono (yoneda.map ρ)) :
    Mono ((Over.post (X := B.obj hS) B.inclusion).map ρ) := by
  have : Mono ρ := yoneda.mono_of_mono_map hρ
  have hQ : Mono ((BigFppfOver.toScheme B S hS).map ρ) := inferInstance
  exact Over.mono_of_mono_left _ (hk := hQ)

/-- A morphism from an étale atlas of `Y` to a sheaf that equalizes the kernel pair factors through
`Y`. -/
theorem exists_hom_of_equalizes_atlas
    {Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y)
    (hZsh : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Z)
    {U : BigFppfOver B S hS} (q : yoneda.obj U ⟶ Y)
    (hs : representableSurjective B S hS q)
    (he : representableEtale B S hS q)
    (f : yoneda.obj U ⟶ Z)
    (hf : pullback.fst q q ≫ f = pullback.snd q q ≫ f) :
    ∃ g : Y ⟶ Z, q ≫ g = f := by
  let K := atlasKernelPair B S hS q hY.diagonal_representable
  obtain ⟨hR, hU, ⟨hc⟩⟩ := isCoequalizer_of_surjectiveEtale
    B S hS q K.s K.t K.kernelPair hY hs he
  have hw : yoneda.map K.s ≫ f = yoneda.map K.t ≫ f := by
    have h₁ := K.kernelPair.isoPullback_hom_fst
    have h₂ := K.kernelPair.isoPullback_hom_snd
    rw [← h₁, Category.assoc, hf, ← Category.assoc, h₂]
  let sf : (⟨yoneda.obj K.R, hR⟩ : Sheaf _ (Type u)) ⟶ ⟨yoneda.obj U, hU⟩ :=
    ⟨yoneda.map K.s⟩
  let tf : (⟨yoneda.obj K.R, hR⟩ : Sheaf _ (Type u)) ⟶ ⟨yoneda.obj U, hU⟩ :=
    ⟨yoneda.map K.t⟩
  let ff : (⟨yoneda.obj U, hU⟩ : Sheaf _ (Type u)) ⟶ ⟨Z, hZsh⟩ := ⟨f⟩
  let fc : Cofork sf tf := Cofork.ofπ ff (show sf ≫ ff = tf ≫ ff from Sheaf.hom_ext hw)
  exact ⟨(hc.desc fc).hom, congrArg (fun k ↦ k.hom) (hc.fac fc WalkingParallelPair.one)⟩

end AlgebraicGeometry.Space
