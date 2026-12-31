/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Preliminaries.SitesAndSheaves.FiniteLimits

/-!
# A coproduct of algebraic spaces is an algebraic space

Let `G` be the coproduct, in the category of sheaves of sets on the big fppf site of a scheme `S`,
of algebraic spaces `F i` over `S` with surjective étale charts `h_{U i} ⟶ F i`.  If the `U i` have
a coproduct in the site, then `G` is an algebraic space over `S`.

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_coproduct_of_mono`: disjoint subobjects of an object of the
  site have a disjoint union in the site.
* `AlgebraicGeometry.BigFppfOver.exists_factor_of_range_le`: a morphism with image in an open
  subscheme factors through it.
* `AlgebraicGeometry.isPullback_yoneda_map_of_isColimit_cofan`: `h_{U i}` is the fibre product of
  `F i` and the coproduct of the `U i` over `G`.
* `AlgebraicGeometry.exists_isPullback_of_isColimit_cofan`: the fibre product of two representable
  presheaves over `G` is representable.
* `AlgebraicGeometry.isAlgebraicSpace_coproduct`: `G` is an algebraic space.

## References

* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe w u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type w}

/-- Let `R k`, for `k : K`, be objects of the big fppf site of `S`.  If the disjoint union of the
schemes `R k` lies in the site, then the `R k` have a disjoint union in the site. -/
theorem BigFppfOver.exists_coproduct_of_contains {K : Type w} [Small.{u} K]
    (R : K → BigFppfOver B S hS)
    (h : B.Contains (∐ fun k ↦ (BigFppfOver.toScheme B S hS).obj (R k))) :
    ∃ (Z : BigFppfOver B S hS) (c : ∀ k, R k ⟶ Z),
      (∀ k, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (c k))) ∧
      (∀ k k', k ≠ k' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (R k))
        (y' : (BigFppfOver.toScheme B S hS).obj (R k')),
        (BigFppfOver.toScheme B S hS).map (c k) y ≠
          (BigFppfOver.toScheme B S hS).map (c k') y') ∧
      ∀ z : (BigFppfOver.toScheme B S hS).obj Z,
        ∃ k, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (c k)) := by
  let Y : K → Scheme.{u} := fun k ↦ (BigFppfOver.toScheme B S hS).obj (R k)
  let Z : BigFppfOver B S hS := siteObject B S hS h
    (Sigma.desc fun k ↦ B.inclusion.map (R k).hom)
  have hc (k : K) : ∃ c : R k ⟶ Z, (BigFppfOver.toScheme B S hS).map c = Sigma.ι Y k :=
    BigFppfOver.exists_hom_of_comp_eq B S hS (X := R k) (Y := Z) _ (Sigma.ι_comp_desc _ _)
  choose c hc using hc
  refine ⟨Z, c, fun k ↦ (hc k).symm ▸ (sigmaOpenCover Y).map_prop k,
    fun k k' hk y y' h ↦ hk ?_, fun z ↦ ?_⟩
  · rw [hc, hc] at h
    exact congrArg Sigma.fst ((sigmaι_eq_iff Y k k' y y').1 h)
  · obtain ⟨k, y, hy⟩ : ∃ (k : K) (y : Y k), Sigma.ι Y k y = z := (sigmaOpenCover Y).exists_eq z
    exact ⟨k, y, (hc k).symm ▸ hy⟩

/-- Let `r i : R i ⟶ Y` be monomorphisms of the big fppf site of `S` with disjoint images.  Then
the `R i` have a disjoint union in the site. -/
theorem BigFppfOver.exists_coproduct_of_mono {Y : BigFppfOver B S hS} {R : I → BigFppfOver B S hS}
    (r : ∀ i, R i ⟶ Y) [∀ i, Mono (r i)]
    (hdisj : ∀ i i', i ≠ i' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (R i))
      (y' : (BigFppfOver.toScheme B S hS).obj (R i')),
      (BigFppfOver.toScheme B S hS).map (r i) y ≠ (BigFppfOver.toScheme B S hS).map (r i') y') :
    ∃ (Z : BigFppfOver B S hS) (c : ∀ k, R k ⟶ Z),
      (∀ k, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (c k))) ∧
      (∀ k k', k ≠ k' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (R k))
        (y' : (BigFppfOver.toScheme B S hS).obj (R k')),
        (BigFppfOver.toScheme B S hS).map (c k) y ≠
          (BigFppfOver.toScheme B S hS).map (c k') y') ∧
      ∀ z : (BigFppfOver.toScheme B S hS).obj Z,
        ∃ k, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (c k)) := by
  classical
  let J := {i : I // Nonempty ((BigFppfOver.toScheme B S hS).obj (R i))}
  have hJ : Function.Injective fun n : J ↦ (BigFppfOver.toScheme B S hS).map (r n.1) n.2.some :=
    fun n m h ↦ Subtype.ext (by_contra fun hne ↦ hdisj _ _ hne _ _ h)
  have : Small.{u} J := small_of_injective hJ
  let X : J → Scheme.{u} := fun n ↦ (BigFppfOver.toScheme B S hS).obj (R n.1)
  have hX : B.Contains (∐ X) := by
    refine ((Scheme.size_congr (Sigma.reindex (equivShrink.{u} J).symm X)).symm.trans_le
      (schemeSize_coproduct_le _ _ (le_max_of_le_right (Scheme.aleph0_le_size _))
        (le_max_of_le_left ((Cardinal.mk_le_of_injective
          (hJ.comp (equivShrink.{u} J).symm.injective)).trans (Cardinal.cantor _).le))
        fun k ↦ Scheme.size_le_of_mono ((BigFppfOver.toScheme B S hS).map (r _)))).trans_lt
      (Scheme.max_two_pow_mk_size_lt_of_isStrongPrelimit B.cutoff_isStrongPrelimit Y.left.property)
  obtain ⟨Z, c, hc, hc', hZ⟩ := BigFppfOver.exists_coproduct_of_contains (fun n : J ↦ R n.1) hX
  have hq (i : I) : ∃ q : R i ⟶ Z, ∀ h : Nonempty ((BigFppfOver.toScheme B S hS).obj (R i)),
      q = c ⟨i, h⟩ := by
    by_cases h : Nonempty ((BigFppfOver.toScheme B S hS).obj (R i))
    · exact ⟨c ⟨i, h⟩, fun _ ↦ rfl⟩
    · exact ⟨(Over.isInitialOfIsInitialLeft (Y := R i) (BigFppfSite.isInitialOfInclusion B
        (isInitial_iff_isEmpty.2 (not_nonempty_iff.1 h)).some)).to Z, fun h' ↦ (h h').elim⟩
  choose q hq using hq
  refine ⟨Z, q, fun i ↦ ?_, fun i i' hi y y' ↦ ?_, fun z ↦ ?_⟩
  · by_cases h : Nonempty ((BigFppfOver.toScheme B S hS).obj (R i))
    · exact hq i h ▸ hc ⟨i, h⟩
    · have := not_nonempty_iff.1 h
      infer_instance
  · rw [hq i ⟨y⟩, hq i' ⟨y'⟩]
    exact hc' ⟨i, ⟨y⟩⟩ ⟨i', ⟨y'⟩⟩ (fun h ↦ hi (congrArg Subtype.val h)) y y'
  · obtain ⟨n, hn⟩ := hZ z
    exact ⟨n.1, hq n.1 n.2 ▸ hn⟩

/-- A morphism of the big fppf site of `S` whose image lies in that of an open immersion factors
through it. -/
theorem BigFppfOver.exists_factor_of_range_le {U V T : BigFppfOver B S hS} (i : U ⟶ V)
    (hi : IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i)) (g : T ⟶ V)
    (hr : Set.range ((BigFppfOver.toScheme B S hS).map g) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map i)) :
    ∃ l : T ⟶ U, l ≫ i = g := by
  have := hi
  have hw : ∀ {X Y : BigFppfOver B S hS} (m : X ⟶ Y),
      (BigFppfOver.toScheme B S hS).map m ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom := by
    intro X Y m
    have h := congrArg B.inclusion.map (Over.w m)
    rwa [B.inclusion.map_comp] at h
  have hφ := IsOpenImmersion.lift_fac ((BigFppfOver.toScheme B S hS).map i)
    ((BigFppfOver.toScheme B S hS).map g) hr
  obtain ⟨ψ, hψ⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS (X := T) (Y := U)
    (IsOpenImmersion.lift ((BigFppfOver.toScheme B S hS).map i)
      ((BigFppfOver.toScheme B S hS).map g) hr)
    (by rw [← hw i, ← Category.assoc, hφ, hw g])
  refine ⟨ψ, (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  rw [Functor.map_comp, hψ, hφ]

/-- Morphisms from `h_T` to a sheaf on the big fppf site of `S` are equal if they agree on a jointly
surjective family of open immersions to `T`. -/
private theorem yoneda_hom_ext_of_openCover {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hH : Presieve.IsSheaf (BigFppfOver.topology B S hS) H) {T : BigFppfOver B S hS}
    {W : I → BigFppfOver B S hS} (p : ∀ i, W i ⟶ T)
    (hoi : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p i)))
    (hcov : ∀ t : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, t ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p i)))
    {x y : yoneda.obj T ⟶ H} (h : ∀ i, yoneda.map (p i) ≫ x = yoneda.map (p i) ≫ y) : x = y := by
  refine yonedaEquiv.injective ((hH _ (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS
    p hoi hcov)).isSeparatedFor.ext ?_)
  rintro T' e ⟨Z, l, _, ⟨i⟩, rfl⟩
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, Functor.map_comp, Category.assoc, h i,
    Category.assoc]

section Coproduct

variable {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {G : Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- The image of a morphism from `T` to the coproduct `V` of the `U i` lies in `U i₀` if the
composite with a morphism of coproducts of sheaves `h_V ⟶ G` factors through `F i₀`. -/
private theorem range_subset_of_isColimit_cofan (ι : ∀ i, F i ⟶ G)
    (hG : IsColimit (Cofan.mk G ι)) {U : I → BigFppfOver B S hS} {V : BigFppfOver B S hS}
    {j : ∀ i, U i ⟶ V} (hV : IsColimit (Cofan.mk V j)) {f : ∀ i, yoneda.obj (U i) ⟶ (F i).obj}
    {v : yoneda.obj V ⟶ G.obj} (hfac : ∀ i, yoneda.map (j i) ≫ v = f i ≫ (ι i).hom) {i₀ : I}
    {T : BigFppfOver B S hS} (s : T ⟶ V) (ξ : yoneda.obj T ⟶ (F i₀).obj)
    (h : yoneda.map s ≫ v = ξ ≫ (ι i₀).hom) :
    Set.range ((BigFppfOver.toScheme B S hS).map s) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map (j i₀)) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨k, x, hx⟩ := Set.mem_iUnion.1 ((iUnion_range_toScheme_map_cofan hV).symm ▸
    Set.mem_univ ((BigFppfOver.toScheme B S hS).map s t))
  obtain rfl | hk := eq_or_ne k i₀
  · exact ⟨x, hx⟩
  obtain ⟨y, -, -⟩ := Scheme.exists_preimage_of_isPullback
    ((IsPullback.of_hasPullback s (j k)).map (BigFppfOver.toScheme B S hS)) t x hx.symm
  refine ((Sheaf.isEmpty_toScheme_of_eq_of_ne ι hG hk
    (yonedaEquiv (yoneda.map (pullback.snd s (j k)) ≫ f k))
    (yonedaEquiv (yoneda.map (pullback.fst s (j k)) ≫ ξ)) ?_).false y).elim
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc, ← hfac, ← h,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, pullback.condition]

/-- Let `G` be the coproduct of sheaves of sets `F i` on the big fppf site of `S`, with legs `ι i`,
and `V` the coproduct of objects `U i` of the site, with legs `j i`.  If `v : h_V ⟶ G` restricts to
`f i : h_{U i} ⟶ F i` for each `i`, then `h_{U i₀}` is the fibre product of `h_V` and `F i₀` over
`G`. -/
theorem isPullback_yoneda_map_of_isColimit_cofan (ι : ∀ i, F i ⟶ G)
    (hG : IsColimit (Cofan.mk G ι)) {U : I → BigFppfOver B S hS} {V : BigFppfOver B S hS}
    {j : ∀ i, U i ⟶ V} (hV : IsColimit (Cofan.mk V j))
    {f : ∀ i, yoneda.obj (U i) ⟶ (F i).obj} {v : yoneda.obj V ⟶ G.obj}
    (hfac : ∀ i, yoneda.map (j i) ≫ v = f i ≫ (ι i).hom) (i₀ : I) :
    IsPullback (yoneda.map (j i₀)) (f i₀) v (ι i₀).hom := by
  have hoi := isOpenImmersion_toScheme_map_cofan hV i₀
  have : Mono (j i₀) := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
  have := Sheaf.mono_cofan_inj_bigFppfOver ι hG i₀
  have : Mono (ι i₀).hom := (sheafToPresheaf _ _).map_mono (ι i₀)
  refine .of_forall_yoneda (hfac i₀) fun T s ξ h ↦ ?_
  obtain ⟨s, rfl⟩ := yoneda.map_surjective s
  obtain ⟨l, rfl⟩ := BigFppfOver.exists_factor_of_range_le (j i₀) hoi s
    (range_subset_of_isColimit_cofan ι hG hV hfac s ξ h)
  refine ⟨yoneda.map l, ⟨(Functor.map_comp _ _ _).symm, ?_⟩, fun m hm ↦ ?_⟩
  · rw [← cancel_mono (ι i₀).hom, Category.assoc, ← hfac, ← Functor.map_comp_assoc, h]
  · rw [← cancel_mono (yoneda.map (j i₀)), hm.1, Functor.map_comp]

/-- Let `c i : R i ⟶ Z` be open immersions that cover `Z`, and let `e : h_Z ⟶ H` restrict to
monomorphisms `m i : h_{R i} ⟶ H`.  If `s : T ⟶ Z` and the fibre products `D i` of `m i` and
`h_T ⟶ H` have disjoint images in `T`, then `D i ⟶ R i ⟶ Z` is `D i ⟶ T ⟶ Z`. -/
private theorem comp_eq_of_isPullback {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {R : I → BigFppfOver B S hS} {Z : BigFppfOver B S hS} (c : ∀ i, R i ⟶ Z)
    (hoi : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (c i)))
    (hcov : ∀ z : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ i, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (c i)))
    (m : ∀ i, yoneda.obj (R i) ⟶ H) [∀ i, Mono (m i)] {e : yoneda.obj Z ⟶ H}
    (he : ∀ i, yoneda.map (c i) ≫ e = m i) {T : BigFppfOver B S hS} (s : T ⟶ Z)
    {D : I → BigFppfOver B S hS} {p : ∀ i, D i ⟶ T} {r : ∀ i, D i ⟶ R i}
    (hr : ∀ i, IsPullback (yoneda.map (r i)) (yoneda.map (p i)) (m i) (yoneda.map s ≫ e))
    (hdisj : ∀ i i', i ≠ i' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (D i))
      (y' : (BigFppfOver.toScheme B S hS).obj (D i')),
      (BigFppfOver.toScheme B S hS).map (p i) y ≠ (BigFppfOver.toScheme B S hS).map (p i') y')
    (i : I) : p i ≫ s = r i ≫ c i := by
  obtain ⟨l, hl⟩ : ∃ l, l ≫ c i = p i ≫ s := by
    refine BigFppfOver.exists_factor_of_range_le (c i) (hoi i) (p i ≫ s) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, x, hx⟩ := hcov ((BigFppfOver.toScheme B S hS).map (p i ≫ s) t)
    obtain rfl | hk := eq_or_ne k i
    · exact ⟨x, hx⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_hasPullback (p i ≫ s) (c k)).map (BigFppfOver.toScheme B S hS)) t x hx.symm
    obtain ⟨q, -, hq⟩ := (hr k).exists_lift (yoneda.map (pullback.snd (p i ≫ s) (c k)))
      (yoneda.map (pullback.fst (p i ≫ s) (c k) ≫ p i)) (by
        rw [← he, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← pullback.condition,
          Category.assoc])
    obtain ⟨q, rfl⟩ := yoneda.map_surjective q
    refine (hdisj k i hk ((BigFppfOver.toScheme B S hS).map q y)
      ((BigFppfOver.toScheme B S hS).map (pullback.fst (p i ≫ s) (c k)) y) ?_).elim
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      yoneda.map_injective ((Functor.map_comp _ _ _).trans hq)]
  have : l = r i := yoneda.map_injective <| by
    rw [← cancel_mono (m i), ← he, ← Functor.map_comp_assoc, hl, he, (hr i).w,
      Functor.map_comp_assoc]
  rw [← hl, this]

/-- Let `c i : R i ⟶ Z` be open immersions of the big fppf site of `S` with disjoint images that
cover `Z`, and let `m i : h_{R i} ⟶ H` be monomorphisms to a sheaf.  If every `x : h_T ⟶ H`
decomposes `T` into the fibre products of `x` and the `m i`, then `h_Z ≅ H`. -/
private theorem exists_isIso_of_forall_decomposition {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hH : Presieve.IsSheaf (BigFppfOver.topology B S hS) H) {R : I → BigFppfOver B S hS}
    {Z : BigFppfOver B S hS} (c : ∀ i, R i ⟶ Z)
    (hoi : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (c i)))
    (hdisj : ∀ i i', i ≠ i' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (R i))
      (y' : (BigFppfOver.toScheme B S hS).obj (R i')),
      (BigFppfOver.toScheme B S hS).map (c i) y ≠ (BigFppfOver.toScheme B S hS).map (c i') y')
    (hcov : ∀ z : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ i, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (c i)))
    (m : ∀ i, yoneda.obj (R i) ⟶ H) [∀ i, Mono (m i)]
    (hm : ∀ ⦃T : BigFppfOver B S hS⦄ (x : yoneda.obj T ⟶ H),
      ∃ (D : I → BigFppfOver B S hS) (p : ∀ i, D i ⟶ T) (r : ∀ i, D i ⟶ R i),
        (∀ i, IsPullback (yoneda.map (r i)) (yoneda.map (p i)) (m i) x) ∧
        (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p i))) ∧
        (∀ i i', i ≠ i' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (D i))
          (y' : (BigFppfOver.toScheme B S hS).obj (D i')),
          (BigFppfOver.toScheme B S hS).map (p i) y ≠
            (BigFppfOver.toScheme B S hS).map (p i') y') ∧
        ∀ t : (BigFppfOver.toScheme B S hS).obj T,
          ∃ i, t ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p i))) :
    ∃ e : yoneda.obj Z ⟶ H, IsIso e := by
  obtain ⟨z, hz⟩ := BigFppfOver.exists_section_of_disjoint_openCover hH c hoi hdisj hcov
    fun i ↦ yonedaEquiv (m i)
  obtain ⟨e, rfl⟩ := yonedaEquiv.surjective z
  have he (i : I) : yoneda.map (c i) ≫ e = m i :=
    yonedaEquiv.injective (by rw [← yonedaEquiv_naturality, hz])
  have hsheaf := (isSheaf_iff_isSheaf_of_type _ _).1 (BigFppfOver.isSheaf_yoneda_obj B S hS Z)
  refine ⟨e, (NatTrans.isIso_iff_isIso_app e).2 fun ⟨T⟩ ↦ (isIso_iff_bijective _).2
    ⟨fun s s' hs ↦ ?_, fun x ↦ ?_⟩⟩
  · have hs' : yoneda.map s ≫ e = yoneda.map s' ≫ e := yonedaEquiv.injective (by
      simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using hs)
    obtain ⟨D, p, r, hr, hp, hpd, hpc⟩ := hm (yoneda.map s ≫ e)
    refine yoneda.map_injective (yoneda_hom_ext_of_openCover hsheaf p hp hpc fun i ↦ ?_)
    rw [← Functor.map_comp, ← Functor.map_comp,
      comp_eq_of_isPullback c hoi hcov m he s hr hpd i,
      comp_eq_of_isPullback c hoi hcov m he s' (fun i ↦ hs' ▸ hr i) hpd i]
  · obtain ⟨x, rfl⟩ := yonedaEquiv.surjective x
    obtain ⟨D, p, r, hr, hp, hpd, hpc⟩ := hm x
    obtain ⟨s, hs⟩ := BigFppfOver.exists_section_of_disjoint_openCover hsheaf p hp hpd hpc
      fun i ↦ r i ≫ c i
    have hs' (i : I) : p i ≫ s = r i ≫ c i := hs i
    refine ⟨s, ?_⟩
    have : yoneda.map s ≫ e = x := yoneda_hom_ext_of_openCover hH p hp hpc fun i ↦ by
      rw [← Functor.map_comp_assoc, hs', Functor.map_comp_assoc, he, (hr i).w]
    rw [← this, yonedaEquiv_comp, yonedaEquiv_yoneda_map]

/-- Let `A = F ×[G] X`, `C = F ×[G] Y` and `Q = X ×[G] Y`.  Then `A ×[F] C = F ×[G] Q`. -/
private theorem isPullback_of_isPullback_of_isPullback {D : Type*} [Category D]
    {X Y F G A C R Q : D} {i : F ⟶ G} {g : X ⟶ G} {k : Y ⟶ G} {zA : A ⟶ F} {pA : A ⟶ X}
    {zC : C ⟶ F} {pC : C ⟶ Y} {qA : R ⟶ A} {qC : R ⟶ C} {a : Q ⟶ X} {c : Q ⟶ Y} {m : R ⟶ Q}
    (hA : IsPullback zA pA i g) (hC : IsPullback zC pC i k) (hR : IsPullback qA qC zA zC)
    (hQ : IsPullback a c g k) (hma : m ≫ a = qA ≫ pA) (hmc : m ≫ c = qC ≫ pC) :
    IsPullback (qA ≫ zA) m i (a ≫ g) := by
  refine .mk' (by rw [Category.assoc, hA.w, reassoc_of% hma]) (fun T φ φ' h h' ↦ ?_)
    fun T x y hxy ↦ ?_
  · refine hR.hom_ext (hA.hom_ext (by simpa using h) ?_) (hC.hom_ext ?_ ?_)
    · simpa [hma] using congrArg (· ≫ a) h'
    · simpa [hR.w] using h
    · simpa [hmc] using congrArg (· ≫ c) h'
  · obtain ⟨l, hl, hl'⟩ := hA.exists_lift x (y ≫ a) (by rw [hxy, Category.assoc])
    obtain ⟨n, hn, hn'⟩ := hC.exists_lift x (y ≫ c) (by rw [hxy, hQ.w, Category.assoc])
    obtain ⟨r, rfl, rfl⟩ := hR.exists_lift l n (hl.trans hn.symm)
    refine ⟨r, by rw [← hl, Category.assoc], hQ.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hma, ← hl', Category.assoc]
    · rw [Category.assoc, hmc, ← hn', Category.assoc]

/-- Let `G` be the coproduct of sheaves of sets `F i` on the big fppf site of `S` with representable
diagonals.  For morphisms `h_a ⟶ G` and `h_c ⟶ G`, the fibre products of `F i` and `h_a ×[G] h_c`
over `G` are representable by objects whose images in `a` are disjoint. -/
private theorem exists_isPullback_fst_comp (ι : ∀ i, F i ⟶ G) (hG : IsColimit (Cofan.mk G ι))
    (hd : ∀ i, yoneda.relativelyRepresentable (diag (F i).obj))
    {a c : BigFppfOver B S hS} (g : yoneda.obj a ⟶ G.obj) (k : yoneda.obj c ⟶ G.obj) :
    ∃ (R : I → BigFppfOver B S hS) (ra : ∀ i, R i ⟶ a) (rc : ∀ i, R i ⟶ c)
      (z : ∀ i, yoneda.obj (R i) ⟶ (F i).obj) (m : ∀ i, yoneda.obj (R i) ⟶ pullback g k),
      (∀ i, m i ≫ pullback.fst g k = yoneda.map (ra i)) ∧
      (∀ i, m i ≫ pullback.snd g k = yoneda.map (rc i)) ∧
      (∀ i, IsPullback (z i) (m i) (ι i).hom (pullback.fst g k ≫ g)) ∧
      ∀ i i', i ≠ i' → ∀ y y', (BigFppfOver.toScheme B S hS).map (ra i) y ≠
        (BigFppfOver.toScheme B S hS).map (ra i') y' := by
  obtain ⟨A, pA, zA, hA, -, hAd, -⟩ :=
    Sheaf.exists_isPullback_decomposition_of_isColimit_cofan ι hG g
  obtain ⟨C, pC, zC, hC, -, -, -⟩ :=
    Sheaf.exists_isPullback_decomposition_of_isColimit_cofan ι hG k
  have hR (i : I) : ∃ (R : BigFppfOver B S hS) (qA : R ⟶ A i) (qC : R ⟶ C i),
      IsPullback (yoneda.map qA) (yoneda.map qC) (zA i) (zC i) := by
    obtain ⟨R, qA, qC, h⟩ := Functor.relativelyRepresentable.of_diag (hd i) (zC i) (zA i)
    obtain ⟨qC, rfl⟩ := yoneda.map_surjective qC
    exact ⟨R, qA, qC, h.flip⟩
  choose R qA qC hR using hR
  let m (i : I) : yoneda.obj (R i) ⟶ pullback g k :=
    pullback.lift (yoneda.map (qA i ≫ pA i)) (yoneda.map (qC i ≫ pC i)) (by
      rw [Functor.map_comp_assoc, Functor.map_comp_assoc, ← (hA i).w, ← (hC i).w,
        reassoc_of% (hR i).w])
  refine ⟨R, fun i ↦ qA i ≫ pA i, fun i ↦ qC i ≫ pC i, fun i ↦ yoneda.map (qA i) ≫ zA i, m,
    fun i ↦ pullback.lift_fst _ _ _, fun i ↦ pullback.lift_snd _ _ _, fun i ↦
      isPullback_of_isPullback_of_isPullback (hA i) (hC i) (hR i) (.of_hasPullback g k)
        ((pullback.lift_fst _ _ _).trans (Functor.map_comp _ _ _))
        ((pullback.lift_snd _ _ _).trans (Functor.map_comp _ _ _)), fun i i' hi y y' h ↦ ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  exact hAd i i' hi _ _ h

/-- Let `G` be the coproduct of sheaves of sets `F i` on the big fppf site of `S` with representable
diagonals.  Then the fibre product of two morphisms `h_a ⟶ G` and `h_c ⟶ G` is representable. -/
theorem exists_isPullback_of_isColimit_cofan (ι : ∀ i, F i ⟶ G) (hG : IsColimit (Cofan.mk G ι))
    (hd : ∀ i, yoneda.relativelyRepresentable (diag (F i).obj))
    {a c : BigFppfOver B S hS} (g : yoneda.obj a ⟶ G.obj) (k : yoneda.obj c ⟶ G.obj) :
    ∃ (Z : BigFppfOver B S hS) (πa : Z ⟶ a) (πc : Z ⟶ c),
      IsPullback (yoneda.map πa) (yoneda.map πc) g k := by
  obtain ⟨R, ra, rc, z, m, hma, hmc, hm, hdisj⟩ := exists_isPullback_fst_comp ι hG hd g k
  have hm' (i : I) : Mono (m i) := (MorphismProperty.monomorphisms _).of_isPullback (hm i)
    (have := Sheaf.mono_cofan_inj_bigFppfOver ι hG i; (sheafToPresheaf _ _).map_mono (ι i))
  have hmono (i : I) : Mono (prod.lift (ra i) (rc i)) := ⟨fun x y hxy ↦
    yoneda.map_injective <| (cancel_mono (m i)).1 <| pullback.hom_ext
      (by simpa [hma] using congrArg (fun f ↦ yoneda.map (f ≫ prod.fst)) hxy)
      (by simpa [hmc] using congrArg (fun f ↦ yoneda.map (f ≫ prod.snd)) hxy)⟩
  obtain ⟨Z, q, hq, hqd, hqc⟩ := BigFppfOver.exists_coproduct_of_mono
    (fun i ↦ prod.lift (ra i) (rc i)) fun i i' hi y y' h ↦ hdisj i i' hi y y' (by
      simpa only [← Scheme.Hom.comp_apply, ← Functor.map_comp, prod.lift_fst] using
        congrArg ((BigFppfOver.toScheme B S hS).map prod.fst) h)
  have hsheaf := (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.isSheaf_pullback _ g k
    (BigFppfOver.isSheaf_yoneda_obj B S hS a) (BigFppfOver.isSheaf_yoneda_obj B S hS c) G.property)
  obtain ⟨e, he⟩ := exists_isIso_of_forall_decomposition hsheaf q hq hqd hqc m fun T x ↦ by
    obtain ⟨D, p, z, hz, hp, hpd, hpc⟩ :=
      Sheaf.exists_isPullback_decomposition_of_isColimit_cofan ι hG (x ≫ pullback.fst g k ≫ g)
    have w (i : I) := (hz i).w.trans (Category.assoc _ _ _).symm
    choose r hr using fun i ↦ yoneda.map_surjective ((hm i).lift _ _ (w i))
    exact ⟨D, p, r, fun i ↦ .of_right (by rw [hr, (hm i).lift_fst]; exact hz i)
      (by rw [hr, (hm i).lift_snd]) (hm i), hp, hpd, hpc⟩
  obtain ⟨πa, ha⟩ := yoneda.map_surjective (e ≫ pullback.fst g k)
  obtain ⟨πc, hc⟩ := yoneda.map_surjective (e ≫ pullback.snd g k)
  exact ⟨Z, πa, πc, .of_iso_pullback ⟨by simp only [ha, hc, Category.assoc, pullback.condition]⟩
    (asIso e) ha.symm hc.symm⟩

/-- A coproduct of sheaves of sets on the big fppf site of `S` with representable diagonals has a
representable diagonal. -/
theorem relativelyRepresentable_diag_of_isColimit_cofan (ι : ∀ i, F i ⟶ G)
    (hG : IsColimit (Cofan.mk G ι))
    (hd : ∀ i, yoneda.relativelyRepresentable (diag (F i).obj)) :
    yoneda.relativelyRepresentable (diag G.obj) :=
  Functor.relativelyRepresentable.diag_of_map_from_obj fun _ g _ k ↦
    let ⟨Z, πa, πc, h⟩ := exists_isPullback_of_isColimit_cofan ι hG hd g k
    ⟨Z, πc, yoneda.map πa, h⟩

/-- Let `G` be the coproduct of sheaves of sets `F i` on the big fppf site of `S` with
representable diagonals, and `V` the coproduct of objects `U i` of the site.  Let `P₀` be a
property of morphisms of schemes that is Zariski local at the target.  If `v : h_V ⟶ G` restricts
to morphisms `h_{U i} ⟶ F i` whose base changes by schemes have `P₀`, then the base changes of `v`
by schemes have `P₀`. -/
theorem presheaf_inverseImage_of_isColimit_cofan (ι : ∀ i, F i ⟶ G)
    (hG : IsColimit (Cofan.mk G ι))
    (hd : ∀ i, yoneda.relativelyRepresentable (diag (F i).obj))
    {U : I → BigFppfOver B S hS} {V : BigFppfOver B S hS} {j : ∀ i, U i ⟶ V}
    (hV : IsColimit (Cofan.mk V j))
    {f : ∀ i, yoneda.obj (U i) ⟶ (F i).obj} {v : yoneda.obj V ⟶ G.obj}
    (hfac : ∀ i, yoneda.map (j i) ≫ v = f i ≫ (ι i).hom)
    {P₀ : MorphismProperty Scheme.{u}} (hloc : IsZariskiLocalAtTarget P₀)
    (hf : ∀ i, (P₀.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (f i)) :
    (P₀.inverseImage (BigFppfOver.toScheme B S hS)).presheaf v := by
  have := MorphismProperty.RespectsIso.inverseImage P₀ (BigFppfOver.toScheme B S hS)
  have hU := isPullback_yoneda_map_of_isColimit_cofan ι hG hV hfac
  have hv : yoneda.relativelyRepresentable v :=
    .of_diag (relativelyRepresentable_diag_of_isColimit_cofan ι hG hd) v
  refine MorphismProperty.relative_of_snd hv fun c k ↦ ?_
  obtain ⟨A, p, z, hz, hp, -, hcov⟩ :=
    Sheaf.exists_isPullback_decomposition_of_isColimit_cofan ι hG k
  rw [MorphismProperty.inverseImage_iff]
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (K := Scheme.zariskiPrecoverage)
    (R := Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj (A i))
      (fun i ↦ (BigFppfOver.toScheme B S hS).map (p i))) ?_ ?_
  · rw [Scheme.zariskiPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨hcov, hp⟩
  rintro _ _ _ ⟨i⟩
  have h := ((IsPullback.of_hasPullback (hv.snd k) (p i)).map yoneda).paste_horiz (hv.isPullback k)
  rw [← (hz i).w] at h
  have w := h.w.trans (Category.assoc _ _ _).symm
  have hi := (hf i).property (z i) _ _
    (.of_right (by rw [(hU i).lift_fst]; exact h) ((hU i).lift_snd _ _ w) (hU i))
  change P₀ _ at hi
  rw [← PreservesPullback.iso_hom_snd (BigFppfOver.toScheme B S hS)] at hi
  exact (MorphismProperty.cancel_left_of_respectsIso P₀ _ _).1 hi

end Coproduct

/-- Let `G` be the coproduct, in the category of sheaves of sets on the big fppf site of `S`, of
algebraic spaces `F i` over `S` with surjective étale morphisms `f i : h_{U i} ⟶ F i`.  If the
`U i` have a coproduct in the site, then `G` is an algebraic space over `S`. -/
@[stacks 02WQ]
theorem isAlgebraicSpace_coproduct
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type w}
    (F : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i))
    (G : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (ι : ∀ i, (⟨F i, (hF i).isSheaf⟩ :
      Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ G)
    (hG : IsColimit (Cofan.mk G ι))
    (U : I → BigFppfOver B S hS)
    (f : ∀ i, yoneda.obj (U i) ⟶ F i)
    (hsurj : ∀ i, (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (f i))
    (hetale : ∀ i, (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (f i))
    (V : BigFppfOver B S hS)
    (j : ∀ i, U i ⟶ V)
    (hV : IsColimit (Cofan.mk V j)) :
    IsAlgebraicSpace B S hS G.obj := by
  obtain ⟨v, hfac⟩ := exists_hom_yoneda_of_isColimit_cofan ι f hV
  have hd := fun i ↦ (hF i).diagonal_representable
  exact ⟨G.property, relativelyRepresentable_diag_of_isColimit_cofan ι hG hd, V, v,
    presheaf_inverseImage_of_isColimit_cofan ι hG hd hV hfac inferInstance hsurj,
    presheaf_inverseImage_of_isColimit_cofan ι hG hd hV hfac
      (HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale) (Q := RingHom.Etale)) hetale⟩

end AlgebraicGeometry
