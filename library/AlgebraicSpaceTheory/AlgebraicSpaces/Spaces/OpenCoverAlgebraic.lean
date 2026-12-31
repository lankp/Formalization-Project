/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenCoverAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SchemeSizeBounds
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import Preliminaries.Categories.Limits.PullbackChartPasting
public import Preliminaries.Categories.Pullback

/-!
# Algebraic spaces covered by open subspaces

Let `F` be a sheaf on the big fppf site of a scheme `S`, with a family of representable open
immersions `Fᵢ i ⟶ F` from algebraic spaces that cover `F`.  If the coproduct of the `Fᵢ i` is an
algebraic space, then `F` is one.

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_of_open_cover`: the statement above.
* `AlgebraicGeometry.Space.presheafSurjective_of_relativelyRepresentable`: a representable and
  locally surjective morphism of presheaves is surjective.

## References

* [Stacks Project, Tag 02WR](https://stacks.math.columbia.edu/tag/02WR)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Surjectivity and local surjectivity -/

/-- Let `f : F ⟶ G` be representable.  If the restriction along `a : V ⟶ T` of a section of `G` over
`T` lifts to `F`, then the image of `a` lies in that of the base change of `f` to `T`. -/
private theorem mem_range_snd_of_lift {f : F ⟶ G} (hrep : yoneda.relativelyRepresentable f)
    {T V : BigFppfOver B S hS} (t : yoneda.obj T ⟶ G) (a : V ⟶ T) (w : F.obj (op V))
    (hw : f.app (op V) w = G.map a.op (yonedaEquiv t)) (z : (BigFppfOver.toScheme B S hS).obj V) :
    (BigFppfOver.toScheme B S hS).map a z ∈
      Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd t)) := by
  have hb : yonedaEquiv.symm w ≫ f = yoneda.map a ≫ t := yonedaEquiv.injective
    (by simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_naturality] using hw)
  refine ⟨(BigFppfOver.toScheme B S hS).map (hrep.lift (yonedaEquiv.symm w) a hb) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, hrep.lift_snd]

/-- A representable and locally surjective morphism of presheaves on the big fppf site of `S` is
surjective. -/
theorem Space.presheafSurjective_of_relativelyRepresentable (f : F ⟶ G)
    (hrep : yoneda.relativelyRepresentable f)
    (hloc : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  have := MorphismProperty.RespectsIso.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)
  refine MorphismProperty.relative_of_snd hrep fun T g ↦ ⟨fun x ↦ ?_⟩
  obtain ⟨V, a, ⟨z, hz⟩, v, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
    (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) f (yonedaEquiv g)) x
  exact mem_range_snd_of_lift hrep g a z hz v

/-! ### The charts of a covering family -/

section Cover

variable {I : Type v} {Fᵢ : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {P : Sheaf (BigFppfOver.topology B S hS) (Type u)} (ι : ∀ i, Fᵢ i ⟶ P)

/-- Let `P` be the coproduct of sheaves `Fᵢ i`, and let `g : P ⟶ F` be locally surjective.  Every
point of a scheme `T` over `F` lies in the image of the base change of some `Fᵢ i ⟶ F`. -/
private theorem exists_mem_range_snd (hP : IsColimit (Cofan.mk P ι)) (g : P.obj ⟶ F)
    [Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) g] {a : ∀ i, (Fᵢ i).obj ⟶ F}
    (ha : ∀ i, (ι i).hom ≫ g = a i) (hrep : ∀ i, yoneda.relativelyRepresentable (a i))
    {T : BigFppfOver B S hS} (t : yoneda.obj T ⟶ F) (x : (BigFppfOver.toScheme B S hS).obj T) :
    ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map ((hrep i).snd t)) := by
  obtain ⟨V, b, ⟨z, hz⟩, v, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
    (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) g (yonedaEquiv t)) x
  obtain ⟨W, c, hc, w, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
    (CategoryTheory.Sheaf.sieveOfSection_iSup_range_mem
      (BigFppfOver.topology B S hS) ι hP (op V) z) v
  rw [Subfunctor.sieveOfSection_apply, Subfunctor.iSup_obj, Set.mem_iUnion] at hc
  obtain ⟨i, y, hy⟩ := hc
  refine ⟨i, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp]
  refine mem_range_snd_of_lift (hrep i) t (c ≫ b) y ?_ w
  rw [← ha i, NatTrans.comp_app, ConcreteCategory.comp_apply, hy, NatTrans.naturality_apply, hz,
    ← Functor.map_comp_apply, ← op_comp]

end Cover

/-! ### The diagonal -/

/-- A morphism `W x ⟶ H` to a presheaf for each member of a family of arrows `k x : X x ⟶ T` which
generates a covering sieve, such that `W x` is the fibre product of `X x` and `H` over `T`, is a
locally surjective family. -/
private theorem isLocallySurjective_sigmaDesc_of_isPullback {C : Type*} [Category.{u} C]
    {J : GrothendieckTopology C} {A : Type u} {T : C} {X W : A → C} (k : ∀ x, X x ⟶ T)
    (hk : Sieve.ofArrows X k ∈ J T) {H : Cᵒᵖ ⥤ Type u} {p : H ⟶ yoneda.obj T}
    {q : ∀ x, W x ⟶ X x} (w : ∀ x, yoneda.obj (W x) ⟶ H)
    (hw : ∀ x, IsPullback (yoneda.map (q x)) (w x) (yoneda.map (k x)) p) :
    Presheaf.IsLocallySurjective J (Sigma.desc w) := by
  refine ⟨fun {V} ζ ↦ ?_⟩
  obtain ⟨α, hα⟩ := yoneda.map_surjective (yonedaEquiv.symm ζ ≫ p)
  refine J.superset_covering ?_ (J.pullback_stable α hk)
  rintro V' β ⟨_, b, _, ⟨x⟩, fac⟩
  obtain ⟨m, -, hm⟩ := (hw x).exists_lift (yoneda.map b) (yoneda.map β ≫ yonedaEquiv.symm ζ)
    (by rw [Category.assoc, ← hα, ← Functor.map_comp, ← Functor.map_comp, fac])
  refine ⟨yonedaEquiv (m ≫ Sigma.ι (fun y ↦ yoneda.obj (W y)) x), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, Sigma.ι_comp_desc, hm, ← yonedaEquiv_naturality,
    Equiv.apply_symm_apply]

private instance isStableUnderBaseChange_openImmersionOver :
    (openImmersionOver B S hS).IsStableUnderBaseChange :=
  ⟨fun sq h ↦ MorphismProperty.of_isPullback (P := @IsOpenImmersion.{u})
    (sq.map (BigFppfOver.toScheme B S hS)) h⟩

/-- Let `f : h_X ⟶ G` be representable and `t : h_T ⟶ G`.  For a monomorphism `k : X ⟶ Y`, the
fibre product `X ×[G] T` is a subobject of `Y ⨯ T`. -/
private theorem mono_prodLift {X Y T : BigFppfOver B S hS} {f : yoneda.obj X ⟶ G}
    (hf : yoneda.relativelyRepresentable f) (k : X ⟶ Y) [Mono k] (t : yoneda.obj T ⟶ G) :
    Mono (prod.lift (hf.fst' t ≫ k) (hf.snd t)) :=
  ⟨fun a b hab ↦ hf.hom_ext' ((cancel_mono k).1 (by simpa using hab =≫ prod.fst))
    (by simpa using hab =≫ prod.snd)⟩

/-- Let `F` be a sheaf on the big fppf site of `S` and `t : h_T ⟶ F`.  If `T` is covered by open
subschemes whose morphism to `F` is representable, then `t` is representable. -/
private theorem relativelyRepresentable_of_forall_exists_isOpenImmersion
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) {T : BigFppfOver B S hS}
    (t : yoneda.obj T ⟶ F)
    (h : ∀ x : (BigFppfOver.toScheme B S hS).obj T, ∃ (X : BigFppfOver B S hS) (k : X ⟶ T),
      IsOpenImmersion ((BigFppfOver.toScheme B S hS).map k) ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map k) ∧
      yoneda.relativelyRepresentable (yoneda.map k ≫ t)) :
    yoneda.relativelyRepresentable t := by
  rw [yoneda_relativelyRepresentable_iff_pullback_representable]
  intro T' ξ
  choose X k hk hx hr using h
  have hyon := BigFppfOver.isSheaf_yoneda_obj B S hS
  let t' : yoneda.obj T' ⟶ F := yonedaEquiv.symm ξ
  let H : Sheaf (BigFppfOver.topology B S hS) (Type u) :=
    ⟨pullback t' t, Presheaf.isSheaf_pullback _ t' t (hyon T') (hyon T) hF⟩
  let w (x) : yoneda.obj ((hr x).pullback t') ⟶ H.obj :=
    (IsPullback.of_hasPullback t' t).lift (yoneda.map ((hr x).snd t'))
      (yoneda.map ((hr x).fst' t') ≫ yoneda.map (k x))
      (by simpa only [Category.assoc] using ((hr x).isPullback' t').w.symm)
  have hw (x) : IsPullback (yoneda.map ((hr x).fst' t')) (w x) (yoneda.map (k x))
      (pullback.snd t' t) :=
    isPullback_chart_into_pullback ((hr x).isPullback' t') (IsPullback.of_hasPullback t' t).flip
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (openImmersionOver B S hS)
  have hmono (x) : Mono (k x) :=
    have := hk x
    (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
  have hm (x) := mono_prodLift (hr x) (k x) t'
  exact isRepresentable_of_openCharts H (fun x ↦ (hr x).pullback t') w
    (fun x ↦ MorphismProperty.of_isPullback (hw x) (MorphismProperty.relative_map (hk x)))
    (Space.mk_points_lt_cutoff B S hS T)
    (Scheme.max_two_pow_mk_size_lt_of_isStrongPrelimit B.cutoff_isStrongPrelimit
      (T ⨯ T').left.property)
    (fun x ↦ Scheme.size_le_of_mono ((BigFppfOver.toScheme B S hS).map
      (prod.lift ((hr x).fst' t' ≫ k x) ((hr x).snd t'))))
    (isLocallySurjective_sigmaDesc_of_isPullback k
      (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS k hk fun x ↦ ⟨x, hx x⟩) w hw)

/-- Let `a : F₀ ⟶ F` be representable, with `F₀` an algebraic space.  For `t : h_T ⟶ F`, the
composite of the base change of `a` to `T` with `t` is representable. -/
private theorem relativelyRepresentable_yoneda_map_snd_comp {F₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF₀ : IsAlgebraicSpace B S hS F₀) {a : F₀ ⟶ F} (ha : yoneda.relativelyRepresentable a)
    {T : BigFppfOver B S hS} (t : yoneda.obj T ⟶ F) :
    yoneda.relativelyRepresentable (yoneda.map (ha.snd t) ≫ t) := by
  rw [← ha.w t]
  exact yoneda.relativelyRepresentable.comp_mem _ _
    (Functor.relativelyRepresentable.of_diag hF₀.diagonal_representable _) ha

/-! ### The atlas -/

/-- A morphism of schemes `p : V ⟶ T` is étale if `V` is covered by open immersions whose composite
with `p` is étale. -/
private theorem etale_of_forall_exists {V T : Scheme.{u}} (p : V ⟶ T)
    (h : ∀ x : V, ∃ (W : Scheme.{u}) (b : W ⟶ V), IsOpenImmersion b ∧ x ∈ Set.range b ∧
      Etale (b ≫ p)) : Etale p := by
  choose W b hb hx he using h
  have : IsZariskiLocalAtSource (@Etale.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale.{u})
    (Scheme.Cover.mkOfCovers V W b (fun x ↦ ⟨x, hx x⟩) hb)).2 he

/-- Let `P` be the coproduct of sheaves `Fᵢ i`, let `g : P ⟶ F` be such that the composites
`Fᵢ i ⟶ F` are open immersions, and let `f : h_U ⟶ P` be étale.  If `f ≫ g` is representable, then
it is étale. -/
private theorem presheaf_etale_comp {I : Type v}
    {Fᵢ : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)} (ι : ∀ i, Fᵢ i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) (g : P.obj ⟶ F)
    (hopen : ∀ i, (MorphismProperty.inverseImage
      (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ((ι i).hom ≫ g))
    {U : BigFppfOver B S hS} {f : yoneda.obj U ⟶ P.obj}
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f)
    (hfg : yoneda.relativelyRepresentable (f ≫ g)) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (f ≫ g) := by
  have hι (i) := (coproductIncl_isOpenImmersion B S hS Fᵢ P ι hP i).rep
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have := MorphismProperty.RespectsIso.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS))
  have := MorphismProperty.relative_isStableUnderComposition (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS))
  have he (i) : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf
      (yoneda.map ((hι i).snd f) ≫ f ≫ g) := by
    rw [← Category.assoc, ← (hι i).w f, Category.assoc]
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback ((hι i).isPullback f).flip hf)
      (MorphismProperty.relative_monotone
        (fun _ _ _ (_ : IsOpenImmersion _) ↦ (inferInstance : Etale _)) _ (hopen i))
  refine MorphismProperty.relative_of_snd hfg fun T t ↦ etale_of_forall_exists _ fun x ↦ ?_
  obtain ⟨i, y, hy⟩ := exists_mem_range_snd ι hP (𝟙 P.obj) (fun _ ↦ Category.comp_id _) hι f
    ((BigFppfOver.toScheme B S hS).map (hfg.fst' t) x)
  have sq := IsPullback.of_hasPullback ((hι i).snd f) (hfg.fst' t)
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback
    (sq.map (BigFppfOver.toScheme B S hS)) y x hy
  refine ⟨_, (BigFppfOver.toScheme B S hS).map (pullback.snd ((hι i).snd f) (hfg.fst' t)),
    MorphismProperty.of_isPullback (P := @IsOpenImmersion.{u})
      (sq.map (BigFppfOver.toScheme B S hS))
      ((coproductIncl_isOpenImmersion B S hS Fᵢ P ι hP i).property_snd f), ⟨z, hz⟩, ?_⟩
  rw [← Functor.map_comp]
  exact (he i).property t (yoneda.map (pullback.fst ((hι i).snd f) (hfg.fst' t))) _
    (by simpa using (sq.map yoneda).paste_vert (hfg.isPullback' t))

/-! ### Glueing -/

/-- **[Stacks, Tag 02WR].** Let `F` be a sheaf on the big fppf site of `S`, and let `g : G ⟶ F` be
locally surjective, where `G` is the coproduct of algebraic spaces `Fᵢ i` over `S`.  If `G` is an
algebraic space and each `Fᵢ i ⟶ F` is a representable open immersion, then `F` is an algebraic
space. -/
@[stacks 02WR]
theorem isAlgebraicSpace_of_open_cover
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (I : Type v)
    (Fᵢ : I → Sheaf (BigFppfOver.topology B S hS) (Type u))
    (hFᵢ : ∀ i, IsAlgebraicSpace B S hS (Fᵢ i).obj)
    (G : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (ι : ∀ i, Fᵢ i ⟶ G)
    (hcoprod : IsColimit (Cofan.mk G ι))
    (g : G.obj ⟶ F)
    (hopen : ∀ i, (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) ((ι i).hom ≫ g))
    (hsurj : Presheaf.IsLocallySurjective
      (BigFppfOver.topology B S hS) g)
    (hG : IsAlgebraicSpace B S hS G.obj) :
    IsAlgebraicSpace B S hS F := by
  have hdiag : yoneda.relativelyRepresentable (diag F) := by
    rw [Functor.relativelyRepresentable.diag_iff]
    intro T t
    refine relativelyRepresentable_of_forall_exists_isOpenImmersion hF t fun x ↦ ?_
    obtain ⟨i, hi⟩ := exists_mem_range_snd ι hcoprod g (fun _ ↦ rfl) (fun i ↦ (hopen i).rep) t x
    exact ⟨_, (hopen i).rep.snd t, (hopen i).property_snd t, hi,
      relativelyRepresentable_yoneda_map_snd_comp (hFᵢ i) _ t⟩
  obtain ⟨U, f, hfs, hfe⟩ := hG.exists_atlas
  have := isLocallySurjective_of_surjective_etale B S hS f hfs hfe
  have hfg := Functor.relativelyRepresentable.of_diag hdiag (f ≫ g)
  exact ⟨hF, hdiag, U, f ≫ g,
    Space.presheafSurjective_of_relativelyRepresentable (f ≫ g) hfg inferInstance,
    presheaf_etale_comp ι hcoprod g hopen hfe hfg⟩

end AlgebraicGeometry
