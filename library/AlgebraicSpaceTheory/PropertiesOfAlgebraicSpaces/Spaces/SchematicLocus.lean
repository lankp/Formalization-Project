/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchematicLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingCover

/-!
# Unions of representable open subspaces

## Main results

* `CategoryTheory.Subfunctor.isPullback_lift`: a subfunctor of the source of a morphism which is the
  preimage of a subfunctor of the target is the fibre product.
* `AlgebraicGeometry.Space.isOpenImmersion_sheafify_iSup_ι`: the sheafified union of a family of
  open subspaces is an open subfunctor.
* `AlgebraicGeometry.Space.isRepresentable_sheafify_iSup`,
  `AlgebraicGeometry.Space.isOpenSubspace_sheafify_iSup`: the sheafified union of a small family of
  representable open subspaces is a representable open subspace.
* `AlgebraicGeometry.Space.exists_charts_sheafify_iSup`: the family of open immersions into this
  union.

## References

* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F F' : Cᵒᵖ ⥤ Type w}

/-- If a morphism `g` maps the sections of a subfunctor `N` to sections of `G`, then the range of
the restriction of `g` to `N` is contained in `G`. -/
theorem range_comp_ι_le (G : Subfunctor F) (g : F' ⟶ F) (N : Subfunctor F')
    (hN : ∀ (W : Cᵒᵖ) (x : F'.obj W), x ∈ N.obj W → g.app W x ∈ G.obj W) :
    range (N.ι ≫ g) ≤ G := by
  rintro W _ ⟨x, rfl⟩
  exact hN W x.1 x.2

/-- A subfunctor `N` consisting of the sections which `g` maps to a subfunctor `G` is the fibre
product of the inclusion of `G` and `g`. -/
theorem isPullback_lift (G : Subfunctor F) (g : F' ⟶ F) (N : Subfunctor F')
    (hN : ∀ (W : Cᵒᵖ) (x : F'.obj W), x ∈ N.obj W ↔ g.app W x ∈ G.obj W) :
    IsPullback (lift (N.ι ≫ g) (range_comp_ι_le G g N fun W x hx ↦ (hN W x).1 hx))
      N.ι G.ι g := by
  have hfac : lift (N.ι ≫ g) (range_comp_ι_le G g N fun W x hx ↦ (hN W x).1 hx) ≫ G.ι
      = N.ι ≫ g := lift_ι _ _
  have key : ∀ c : PullbackCone G.ι g, range c.snd ≤ N := by
    rintro c W _ ⟨z, rfl⟩
    refine (hN W _).2 ?_
    have h : (c.fst ≫ G.ι).app W z = (c.snd ≫ g).app W z := by rw [c.condition]
    simp only [NatTrans.comp_app, types_comp_apply, ι_app] at h
    exact h ▸ (c.fst.app W z).2
  refine IsPullback.of_isLimit' (CommSq.mk hfac)
    (PullbackCone.IsLimit.mk hfac (fun c ↦ lift c.snd (key c)) (fun c ↦ ?_)
      (fun c ↦ rfl) (fun c m _ h₂ ↦ ?_))
  · rw [← cancel_mono G.ι, Category.assoc, hfac]
    exact c.condition.symm ▸ rfl
  · rw [← cancel_mono N.ι]
    exact h₂.trans (lift_ι _ _).symm

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subset of the scheme of an object `a` of the site is the range of an open immersion of
the site. -/
private theorem exists_isOpenImmersion_range_eq (a : BigFppfOver B S hS)
    (V : ((BigFppfOver.toScheme B S hS).obj a).Opens) :
    ∃ (P : BigFppfOver B S hS) (s : P ⟶ a),
      AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map s) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map s) = V := by
  have hV : B.Contains (V : Scheme.{u}) := 
    Scheme.size_lt_of_isOpenImmersion V.ι a.left.property
  let P : BigFppfOver B S hS := Over.mk (ObjectProperty.homMk (X := B.obj hV) (Y := B.obj hS)
    (V.ι ≫ B.inclusion.map a.hom))
  let s : P ⟶ a := Over.homMk (ObjectProperty.homMk (X := B.obj hV) (Y := a.left) V.ι)
    (ObjectProperty.hom_ext _ rfl)
  exact ⟨P, s, inferInstanceAs (AlgebraicGeometry.IsOpenImmersion V.ι), V.range_ι⟩

/-- A morphism `y` of the site factors through an open immersion `s` if its range is contained in
that of `s`. -/
private theorem exists_comp_eq_of_range_subset {a P W : BigFppfOver B S hS} (s : P ⟶ a)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map s)] (y : W ⟶ a)
    (h : Set.range ((BigFppfOver.toScheme B S hS).map y) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map s)) : ∃ m : W ⟶ P, m ≫ s = y := by
  have hl := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ h
  obtain ⟨m, hm⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS
    (AlgebraicGeometry.IsOpenImmersion.lift _ _ h) (by
      rw [← toScheme_map_comp_inclusion_hom B S hS s, ← Category.assoc, hl,
        toScheme_map_comp_inclusion_hom])
  exact ⟨m, (BigFppfOver.toScheme B S hS).map_injective (by rw [Functor.map_comp, hm, hl])⟩

/-- Let `s : P ⟶ a` be an open immersion of the site whose range is the union of the preimages of
the open subspaces `X i` along `g : yoneda.obj a ⟶ F`. The section of `F` given by `s` lies in the
sheafified union of the `X i`. -/
private theorem app_mem_sheafify_iSup {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {ι : Type u}
    {X : ι → Subfunctor F} (hX : ∀ i, IsOpenImmersion B S hS (X i).ι) {a P : BigFppfOver B S hS}
    (g : yoneda.obj a ⟶ F) (s : P ⟶ a)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map s)]
    (hs : ∀ x, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map s) →
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map ((hX i).rep.snd g)))
    (t : ∀ i, (hX i).rep.pullback g ⟶ P) (ht : ∀ i, t i ≫ s = (hX i).rep.snd g) :
    g.app (Opposite.op P) s ∈
      ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).obj (Opposite.op P) := by
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS t (fun i ↦ ?_) fun x ↦ ?_)
  · rw [Sieve.generate_le_iff]
    rintro Z _ ⟨i⟩
    have hmem : t i ≫ s ∈ ((X i).preimage g).obj (Opposite.op _) := by
      rw [← range_yoneda_snd_eq_preimage B S hS g (hX i).rep]
      exact ⟨𝟙 _, (Category.id_comp _).trans (ht i).symm⟩
    exact (congrArg (· ∈ _) (NatTrans.naturality_apply g (t i).op s)).mp
      (le_iSup X i (Opposite.op _) hmem)
  · have : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (t i) ≫
        (BigFppfOver.toScheme B S hS).map s) := by
      rw [← Functor.map_comp, ht]
      exact (hX i).property_snd g
    exact AlgebraicGeometry.IsOpenImmersion.of_comp _ ((BigFppfOver.toScheme B S hS).map s)
  · obtain ⟨i, y, hy⟩ := hs _ ⟨x, rfl⟩
    refine ⟨i, y, ((BigFppfOver.toScheme B S hS).map s).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, ht]
    exact hy

/-- The preimage of the sheafified union of open subspaces along a morphism from a representable
presheaf is the range of an open immersion of the site. -/
private theorem exists_range_eq_preimage_sheafify_iSup {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {ι : Type u} {X : ι → Subfunctor F} (hX : ∀ i, IsOpenImmersion B S hS (X i).ι)
    {a : BigFppfOver B S hS} (g : yoneda.obj a ⟶ F) :
    ∃ (P : BigFppfOver B S hS) (s : P ⟶ a),
      AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map s) ∧
        Subfunctor.range (yoneda.map s) =
          ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).preimage g := by
  have (i : ι) : AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map ((hX i).rep.snd g)) := (hX i).property_snd g
  obtain ⟨P, s, hs, hsV⟩ := exists_isOpenImmersion_range_eq B S hS a
    (⨆ i, ((BigFppfOver.toScheme B S hS).map ((hX i).rep.snd g)).opensRange)
  choose t ht using fun i ↦ exists_comp_eq_of_range_subset B S hS s ((hX i).rep.snd g)
    (hsV.ge.trans'
      (le_iSup (fun i ↦ ((BigFppfOver.toScheme B S hS).map ((hX i).rep.snd g)).opensRange) i))
  refine ⟨P, s, hs, le_antisymm ?_ fun W x hx ↦ exists_comp_eq_of_range_subset B S hS s x ?_⟩
  · rintro W _ ⟨k, rfl⟩
    exact Set.mem_of_eq_of_mem
      (s := ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).obj W)
      (NatTrans.naturality_apply g k.op s) (Subfunctor.map _ k.op
        (app_mem_sheafify_iSup B S hS hX g s
          (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.1 (hsV.le hx)) t ht))
  · rintro _ ⟨w, rfl⟩
    obtain ⟨Z, h, hh, z, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS hx w
    rw [Subfunctor.sieveOfSection_apply, Subfunctor.iSup_obj, Set.mem_iUnion] at hh
    obtain ⟨i, hi⟩ := hh
    have hmem : h ≫ x ∈ ((X i).preimage g).obj (Opposite.op Z) :=
      (congrArg (· ∈ _) (NatTrans.naturality_apply g h.op x)).mpr hi
    rw [← range_yoneda_snd_eq_preimage B S hS g (hX i).rep] at hmem
    obtain ⟨m, hm⟩ := hmem
    refine ⟨(BigFppfOver.toScheme B S hS).map (m ≫ t i) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, Category.assoc, ht]
    exact congrArg (fun k ↦ (BigFppfOver.toScheme B S hS).map k z) hm

/-- The inclusion of the sheafified union of a family of open subspaces is an open immersion. -/
theorem isOpenImmersion_sheafify_iSup_ι {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} (X : ι → Subfunctor F) (hX : ∀ i, IsOpenImmersion B S hS (X i).ι) :
    IsOpenImmersion B S hS
      ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).ι := by
  refine MorphismProperty.relative.of_exists fun a g ↦ ?_
  obtain ⟨P, s, hs, hrange⟩ := exists_range_eq_preimage_sheafify_iSup B S hS hX g
  have : Mono s := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
  obtain ⟨k, hk⟩ := Subfunctor.exists_isPullback_of_range_eq_preimage hrange
  exact ⟨P, k, s, hk, hs⟩

/-- The objects representing the members of a family of open subspaces have jointly locally
surjective open immersions into the sheafified union of the family. -/
theorem exists_charts_sheafify_iSup {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {ι : Type u} (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) :
    ∃ (T : ι → BigFppfOver B S hS) (w : ∀ i, yoneda.obj (T i) ≅ (X i).toFunctor)
      (f : ∀ i, yoneda.obj (T i) ⟶
        ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor),
      (∀ i, f i ≫ ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).ι =
        (w i).hom ≫ (X i).ι) ∧
      (∀ i, IsOpenImmersion B S hS (f i)) ∧
      Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f) := by
  have hle (i : ι) : X i ≤ (⨆ j, X j).sheafify (BigFppfOver.topology B S hS) :=
    (le_iSup X i).trans ((⨆ j, X j).le_sheafify _)
  have hfac (i : ι) : ((X i).toFunctor.reprW.hom ≫ Subfunctor.homOfLe (hle i)) ≫
      ((⨆ j, X j).sheafify (BigFppfOver.topology B S hS)).ι =
      (X i).toFunctor.reprW.hom ≫ (X i).ι := by
    rw [Category.assoc, Subfunctor.homOfLe_ι]
  refine ⟨fun i ↦ (X i).toFunctor.reprX, fun i ↦ (X i).toFunctor.reprW,
    fun i ↦ (X i).toFunctor.reprW.hom ≫ Subfunctor.homOfLe (hle i), hfac, fun i ↦ ?_, ?_⟩
  · refine MorphismProperty.presheaf_of_comp_mono _
      (m := ((⨆ j, X j).sheafify (BigFppfOver.topology B S hS)).ι) ?_
    rw [hfac i]
    exact MorphismProperty.RespectsIso.precomp _ (X i).toFunctor.reprW.hom (X i).ι (hXopen i)
  · refine ⟨fun {W} s ↦ (BigFppfOver.topology B S hS).superset_covering ?_ s.2⟩
    intro W' h hh
    simp only [Subfunctor.sieveOfSection_apply, Subfunctor.iSup_obj, Set.mem_iUnion] at hh
    obtain ⟨i, hi⟩ := hh
    refine ⟨(Sigma.ι (fun j ↦ yoneda.obj (X j).toFunctor.reprX) i).app (Opposite.op W')
      ((X i).toFunctor.reprW.inv.app (Opposite.op W') ⟨F.map h.op s.1, hi⟩), ?_⟩
    rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc, ← NatTrans.comp_app_apply,
      Iso.inv_hom_id_assoc]
    exact Subtype.ext rfl

/-- The sheafified union of a family of representable open subspaces, indexed by a nonempty type
smaller than the cofinality of the cutoff of the site, is representable. -/
theorem isRepresentable_sheafify_iSup
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} [Nonempty ι] (hι : Cardinal.mk ι < B.cutoff.ord.cof)
    (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) :
    ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.IsRepresentable := by
  obtain ⟨T, w, f, -, hfi, hsurj⟩ := exists_charts_sheafify_iSup B S hS X hXopen hXrep
  exact isRepresentable_of_zariskiCover_of_lt_cof B S hS ((isSheaf_iff_isSheaf_of_type _ _).2
    ((⨆ i, X i).sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).1 hF))) hι T f hfi hsurj

/-- The sheafified union of a family of representable open subspaces, indexed by a nonempty type
smaller than the cofinality of the cutoff of the site, is an open subspace. -/
theorem isOpenSubspace_sheafify_iSup
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} [Nonempty ι] (hι : Cardinal.mk ι < B.cutoff.ord.cof)
    (X : ι → Subfunctor F) (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) :
    IsOpenSubspace B S hS ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)) := by
  have hrep := isRepresentable_sheafify_iSup B S hS hF hι X hXopen hXrep
  exact ⟨(isAlgebraicSpace_yoneda B S hS _).of_iso
      ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.reprW,
    isOpenImmersion_sheafify_iSup_ι B S hS hF X hXopen⟩

end AlgebraicGeometry.Space

end
