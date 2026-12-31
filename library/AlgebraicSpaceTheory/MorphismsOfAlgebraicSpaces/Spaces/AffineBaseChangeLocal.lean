/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBaseChangeLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# Affine morphisms of algebraic spaces and disjoint unions of affine charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces. If the base change of `f` to every affine étale
chart of `Y` is affine, then `f` is affine over a surjective étale chart of `Y` that is a disjoint
union of affine schemes.

## Main results

Schemes:

* `AlgebraicGeometry.iSup_opensRange_sigmaι`: the summands of a coproduct cover it.
* `AlgebraicGeometry.exists_finset_isClosed_preimage_opensRange_sigmaι`: finitely many preimages of
  the summands cover a quasi-compact source, and they are closed.
* `AlgebraicGeometry.isOpenImmersion_cover_disjoint_of_iso_sigma`: a coproduct decomposition is a
  disjoint open covering.

The big fppf site over `S`:

* `AlgebraicGeometry.BigFppfOver.exists_lift_of_comp_eq`: a lift of a morphism of the site on
  schemes is a lift in the site.
* `AlgebraicGeometry.BigFppfOver.exists_coproduct_of_mk_le_aleph0`: countable coproducts exist.
* `AlgebraicGeometry.BigFppfOver.exists_finite_decomposition_of_hom_coproduct`: a morphism from a
  quasi-compact object to a coproduct decomposes the source.
* `AlgebraicGeometry.BigFppfOver.existsUnique_section_of_disjoint_openCover`: a sheaf sends a
  disjoint open covering to a product.
* `AlgebraicGeometry.isPullback_of_disjoint_openCover`: a base change is represented if it is
  represented over the members of a disjoint open covering.

Algebraic spaces:

* `AlgebraicGeometry.Space.exists_etaleChart_isAffineHom_of_isEtale_affine`: the statement above.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v w

namespace AlgebraicGeometry

/-- An open subscheme of an affine scheme whose image is closed is affine. -/
theorem isAffine_of_isOpenImmersion_of_isClosed_range {X Z : Scheme.{u}} (f : X ⟶ Z)
    [IsOpenImmersion f] [IsAffine Z] (hf : IsClosed (Set.range f)) : IsAffine X := by
  have : IsClosedImmersion f := IsClosedImmersion.of_isPreimmersion f hf
  exact isAffine_of_isAffineHom f

/-- The summands of a coproduct of schemes cover it. -/
theorem iSup_opensRange_sigmaι {I : Type u} (Y : I → Scheme.{u}) :
    (⨆ i, (Sigma.ι Y i).opensRange) = ⊤ := by
  refine TopologicalSpace.Opens.ext ?_
  rw [Opens.coe_iSup, Opens.coe_top]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk (fun i ↦ Y i)).surjective x
  exact Set.mem_iUnion.2 ⟨i, by simp [sigmaMk_mk]⟩

section Sigma

variable {I : Type u} (Y : I → Scheme.{u}) {Z : Scheme.{u}} (z : Z ⟶ ∐ Y)

/-- The preimages of the summands of a coproduct of schemes cover the source. -/
theorem iSup_preimage_opensRange_sigmaι : (⨆ i, z ⁻¹ᵁ (Sigma.ι Y i).opensRange) = ⊤ := by
  refine TopologicalSpace.Opens.ext ?_
  rw [Opens.coe_iSup, Opens.coe_top]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : z x ∈ (⨆ i, (Sigma.ι Y i).opensRange) := by rw [iSup_opensRange_sigmaι]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact Set.mem_iUnion.2 ⟨i, hi⟩

/-- The preimages of two distinct summands of a coproduct of schemes are disjoint. -/
theorem disjoint_preimage_opensRange_sigmaι {i j : I} (hij : i ≠ j) :
    Disjoint (z ⁻¹ᵁ (Sigma.ι Y i).opensRange) (z ⁻¹ᵁ (Sigma.ι Y j).opensRange) := by
  have h := disjoint_opensRange_sigmaι Y i j hij
  rw [disjoint_iff] at h ⊢
  rw [← Scheme.Hom.preimage_inf, h]
  simp

/-- Finitely many of the preimages of the summands of a coproduct of schemes cover a quasi-compact
source, and they are closed. -/
theorem exists_finset_isClosed_preimage_opensRange_sigmaι [CompactSpace Z] :
    ∃ s : Finset I,
      (⋃ i ∈ s, ((z ⁻¹ᵁ (Sigma.ι Y i).opensRange : Z.Opens) : Set Z)) = Set.univ ∧
      ∀ i ∈ s, IsClosed ((z ⁻¹ᵁ (Sigma.ι Y i).opensRange : Z.Opens) : Set Z) := by
  set V : I → Z.Opens := fun i ↦ z ⁻¹ᵁ (Sigma.ι Y i).opensRange with hV
  have hunion : (Set.univ : Set Z) ⊆ ⋃ i, (V i : Set Z) := by
    intro x _
    have hx : x ∈ (⨆ i, V i) := by rw [hV, iSup_preimage_opensRange_sigmaι]; trivial
    exact Set.mem_iUnion.2 (Opens.mem_iSup.1 hx)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i : I ↦ (V i : Set Z))
    (fun i ↦ (V i).isOpen) hunion
  have hcov : (⋃ i ∈ s, (V i : Set Z)) = Set.univ :=
    Set.eq_univ_of_univ_subset (by simpa using hs)
  refine ⟨s, hcov, fun i _ ↦ ?_⟩
  rw [← isOpen_compl_iff]
  have he : ((V i : Set Z))ᶜ = ⋃ l : {l : I // l ∈ s ∧ l ≠ i}, (V l.1 : Set Z) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨⟨l, _, hli⟩, hxl⟩ hxi ↦ Set.disjoint_left.mp
      (Opens.coe_disjoint.mpr (disjoint_preimage_opensRange_sigmaι Y z hli)) hxl hxi⟩
    obtain ⟨l, hls, hxl⟩ := Set.mem_iUnion₂.mp (hcov.ge (Set.mem_univ x))
    exact ⟨⟨l, hls, fun h ↦ hx (h ▸ hxl)⟩, hxl⟩
  rw [he]
  exact isOpen_iUnion fun l ↦ (V l.1).isOpen

/-- The summands of a scheme that is isomorphic to a coproduct form a disjoint open covering. -/
theorem isOpenImmersion_cover_disjoint_of_iso_sigma {I : Type u} {Y : I → Scheme.{u}}
    {P : Scheme.{u}} (e : (∐ Y) ≅ P) {c : ∀ i, Y i ⟶ P}
    (hc : ∀ i, Sigma.ι Y i ≫ e.hom = c i) :
    (∀ i, IsOpenImmersion (c i)) ∧ (∀ x : P, ∃ i, x ∈ Set.range (c i)) ∧
      Pairwise fun i i' ↦ Disjoint (Set.range (c i)) (Set.range (c i')) := by
  refine ⟨fun i ↦ by rw [← hc i]; infer_instance, fun x ↦ ?_, fun i i' hii' ↦ ?_⟩
  · have hx : e.inv x ∈ (⨆ i, (Sigma.ι Y i).opensRange) := by
      rw [iSup_opensRange_sigmaι]; trivial
    obtain ⟨i, y, hy⟩ := Opens.mem_iSup.1 hx
    refine ⟨i, y, ?_⟩
    rw [← hc i, Scheme.Hom.comp_apply, hy]
    simp
  · change Disjoint (Set.range (c i)) (Set.range (c i'))
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
    rw [← hc i, ← hc i', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hy'
    refine Set.disjoint_left.mp
      (Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι Y i' i hii'.symm)) ⟨y', rfl⟩ ⟨y, ?_⟩
    exact (e.hom.homeomorph.injective hy').symm

/-- Let `P` be the coproduct of the `Y i` and `z : Z ⟶ P`. If the image of `f : Q ⟶ Z` is the
preimage of the summand `Y i`, then the image of `f ≫ z` lies in this summand. -/
private theorem range_comp_subset_of_range_eq_preimage {I : Type u} {Y : I → Scheme.{u}}
    {P Q Z : Scheme.{u}} (e : (∐ Y) ≅ P) (z : Z ⟶ P) (f : Q ⟶ Z) (i : I)
    (hf : Set.range f = (((z ≫ e.inv) ⁻¹ᵁ (Sigma.ι Y i).opensRange : Z.Opens) : Set Z)) :
    Set.range (f ≫ z) ⊆ Set.range (Sigma.ι Y i ≫ e.hom) := by
  rintro _ ⟨x, rfl⟩
  have hx : f x ∈ (((z ≫ e.inv) ⁻¹ᵁ (Sigma.ι Y i).opensRange : Z.Opens) : Set Z) :=
    hf ▸ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy]
  simp

/-- A scheme with a disjoint open covering is the coproduct of its members. -/
private theorem nonempty_isColimit_of_disjoint_cover {σ : Type u} {Y : σ → Scheme.{u}}
    {Z : Scheme.{u}} (f : ∀ a, Y a ⟶ Z) (hf : ∀ a, IsOpenImmersion (f a))
    (hcov : ∀ x : Z, ∃ a, x ∈ Set.range (f a))
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range (f a)) (Set.range (f b))) :
    Nonempty (IsColimit (Cofan.mk Z f)) := by
  refine nonempty_isColimit_cofanMk_of _ (eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 (hcov x)) ?_
  intro a b hab
  simp only [Function.onFun]
  rw [← Opens.coe_disjoint, Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange]
  exact hdisj hab

end Sigma

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of the big fppf site over `S` commutes with the structure morphisms. -/
theorem BigFppfOver.toScheme_map_comp_hom {X Y : BigFppfOver B S hS} (g : X ⟶ Y) :
    (BigFppfOver.toScheme B S hS).map g ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom :=
  (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w g))

/-- Let `q : V ⟶ W` and `r : U ⟶ W` be morphisms of the site. A morphism of schemes `n : U ⟶ V` with
`n ≫ q = r` is a morphism of the site. -/
theorem BigFppfOver.exists_lift_of_comp_eq (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U V W : BigFppfOver B S hS} (q : V ⟶ W) (r : U ⟶ W)
    (n : (BigFppfOver.toScheme B S hS).obj U ⟶ (BigFppfOver.toScheme B S hS).obj V)
    (hn : n ≫ (BigFppfOver.toScheme B S hS).map q = (BigFppfOver.toScheme B S hS).map r) :
    ∃ t : U ⟶ V, (BigFppfOver.toScheme B S hS).map t = n ∧ t ≫ q = r := by
  obtain ⟨t, rfl⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS n (by
    rw [← BigFppfOver.toScheme_map_comp_hom q, ← Category.assoc, hn,
      BigFppfOver.toScheme_map_comp_hom])
  exact ⟨t, rfl, (BigFppfOver.toScheme B S hS).map_injective (by rw [Functor.map_comp, hn])⟩

/-- A countable family `T'` of objects of the big fppf site over `S` has a coproduct `T`, and the
scheme of `T` is the coproduct of the schemes of the `T' a`. -/
theorem BigFppfOver.exists_coproduct_of_mk_le_aleph0 {σ : Type u}
    (hσ : Cardinal.mk σ ≤ Cardinal.aleph0) (T' : σ → BigFppfOver B S hS) :
    ∃ (T : BigFppfOver B S hS) (c : ∀ a, T' a ⟶ T)
      (e : (∐ fun a ↦ (BigFppfOver.toScheme B S hS).obj (T' a)) ≅
        (BigFppfOver.toScheme B S hS).obj T),
      (∀ a, Sigma.ι (fun a ↦ (BigFppfOver.toScheme B S hS).obj (T' a)) a ≫ e.hom =
        (BigFppfOver.toScheme B S hS).map (c a)) ∧
      ∀ {M : BigFppfOver B S hS} (m : ∀ a, T' a ⟶ M), ∃ d : T ⟶ M, ∀ a, c a ≫ d = m a := by
  have hsize :
      (∐ fun a ↦ (BigFppfOver.toScheme B S hS).obj (T' a)).size < B.cutoff :=
    Scheme.size_sigmaObj_lt B.aleph0_lt_cutoff B.aleph0_lt_cutoff_cof hσ _
      fun a ↦ (T' a).left.property
  set T : BigFppfOver B S hS := Over.mk (B.inclusion.preimage (X := B.obj hsize) (Y := B.obj hS)
    (show B.inclusion.obj (B.obj hsize) ⟶ B.inclusion.obj (B.obj hS) from
      Sigma.desc fun a ↦ B.inclusion.map (T' a).hom)) with hT
  have hTmap : B.inclusion.map T.hom =
      Sigma.desc fun a ↦ B.inclusion.map (T' a).hom := B.inclusion.map_preimage _
  have hc : ∀ a, ∃ ψ : T' a ⟶ T, (BigFppfOver.toScheme B S hS).map ψ =
      Sigma.ι (fun a ↦ (BigFppfOver.toScheme B S hS).obj (T' a)) a := fun a ↦
    BigFppfOver.exists_hom_of_comp_eq B S hS _ (by rw [hTmap, Sigma.ι_comp_desc])
  choose c hcmap using hc
  refine ⟨T, c, Iso.refl _, fun a ↦ by rw [Iso.refl_hom, Category.comp_id, hcmap],
    fun {M} m ↦ ?_⟩
  have hφ : (show (BigFppfOver.toScheme B S hS).obj T ⟶
        (BigFppfOver.toScheme B S hS).obj M from
      Sigma.desc fun a ↦ (BigFppfOver.toScheme B S hS).map (m a)) ≫
      B.inclusion.map M.hom = B.inclusion.map T.hom := by
    rw [hTmap]
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    exact BigFppfOver.toScheme_map_comp_hom (m a)
  obtain ⟨d, hd⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS _ hφ
  refine ⟨d, fun a ↦ (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  rw [Functor.map_comp, hd, hcmap a, Sigma.ι_comp_desc]

/-- A morphism of the big fppf site over `S` whose image lies in the image of an open immersion
factors uniquely through it. -/
theorem BigFppfOver.existsUnique_lift_of_isOpenImmersion
    {M N Z : BigFppfOver B S hS} (n : N ⟶ Z)
    (hn : IsOpenImmersion ((BigFppfOver.toScheme B S hS).map n)) (m : M ⟶ Z)
    (hm : Set.range ((BigFppfOver.toScheme B S hS).map m) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map n)) :
    ∃! l : M ⟶ N, l ≫ n = m := by
  have hfac : (IsOpenImmersion.lift ((BigFppfOver.toScheme B S hS).map n)
      ((BigFppfOver.toScheme B S hS).map m) hm) ≫ B.inclusion.map N.hom =
      B.inclusion.map M.hom := by
    rw [← BigFppfOver.toScheme_map_comp_hom n, ← Category.assoc, IsOpenImmersion.lift_fac,
      BigFppfOver.toScheme_map_comp_hom m]
  obtain ⟨l, hl⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS _ hfac
  refine ⟨l, (BigFppfOver.toScheme B S hS).map_injective ?_, fun l' hl' ↦ ?_⟩
  · rw [Functor.map_comp, hl]
    exact IsOpenImmersion.lift_fac _ _ _
  · refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [hl]
    refine (cancel_mono ((BigFppfOver.toScheme B S hS).map n)).mp ?_
    rw [IsOpenImmersion.lift_fac, ← Functor.map_comp, hl']

/-- Let `U` be the coproduct of a family `W` in the big fppf site over `S`, and let `z : Z ⟶ U` be a
morphism with quasi-compact source. Then `Z` is the disjoint union of finitely many open and closed
subobjects, each of which `z` maps to one `W i`. -/
theorem BigFppfOver.exists_finite_decomposition_of_hom_coproduct
    {U : BigFppfOver B S hS} {I : Type u} {W : I → BigFppfOver B S hS}
    (j : ∀ i, W i ⟶ U)
    (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) ≅
      (BigFppfOver.toScheme B S hS).obj U)
    (he : ∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) i ≫ e.hom =
      (BigFppfOver.toScheme B S hS).map (j i))
    (Z : BigFppfOver B S hS) [CompactSpace ((BigFppfOver.toScheme B S hS).obj Z)]
    (z : Z ⟶ U) :
    ∃ (σ : Type u) (_ : Finite σ) (k : σ → I) (Z' : σ → BigFppfOver B S hS)
      (p : ∀ a, Z' a ⟶ Z) (w : ∀ a, Z' a ⟶ W (k a)),
      (∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p a))) ∧
      (∀ a, IsClosed (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))) ∧
      (∀ x : (BigFppfOver.toScheme B S hS).obj Z,
        ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p a))) ∧
      (Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
        (Set.range ((BigFppfOver.toScheme B S hS).map (p b)))) ∧
      Nonempty (IsColimit (Cofan.mk ((BigFppfOver.toScheme B S hS).obj Z)
        fun a ↦ (BigFppfOver.toScheme B S hS).map (p a))) ∧
      (∀ a, w a ≫ j (k a) = p a ≫ z) := by
  obtain ⟨s, hcov, hclosed⟩ := exists_finset_isClosed_preimage_opensRange_sigmaι
    (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i))
    ((BigFppfOver.toScheme B S hS).map z ≫ e.inv)
  choose Y f hfimm hfrange _hfuniv using fun i : I ↦ exists_restrict_bigFppfOver Z
    (((BigFppfOver.toScheme B S hS).map z ≫ e.inv) ⁻¹ᵁ
      (Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) i).opensRange)
  choose w hw using fun i : I ↦ (BigFppfOver.existsUnique_lift_of_isOpenImmersion (j i)
    (by rw [← he i]; infer_instance) (f i ≫ z) (by
      rw [← he i, Functor.map_comp]
      exact range_comp_subset_of_range_eq_preimage e _ _ i (hfrange i))).exists
  have hjoint : ∀ x : (BigFppfOver.toScheme B S hS).obj Z, ∃ a : {i : I // i ∈ s},
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (f a.1)) := by
    intro x
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hcov.ge (Set.mem_univ x))
    exact ⟨⟨i, his⟩, by rw [hfrange i]; exact hxi⟩
  have hpair : Pairwise fun a b : {i : I // i ∈ s} ↦
      Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (f a.1)))
        (Set.range ((BigFppfOver.toScheme B S hS).map (f b.1))) := by
    intro a b hab
    rw [hfrange a.1, hfrange b.1]
    exact Opens.coe_disjoint.mpr
      (disjoint_preimage_opensRange_sigmaι _ _ (fun h ↦ hab (Subtype.ext h)))
  exact ⟨{i : I // i ∈ s}, inferInstance, Subtype.val, fun a ↦ Y a.1, fun a ↦ f a.1,
    fun a ↦ w a.1, fun a ↦ hfimm a.1, fun a ↦ by rw [hfrange a.1]; exact hclosed a.1 a.2, hjoint,
    hpair, nonempty_isColimit_of_disjoint_cover _ (fun a ↦ hfimm a.1) hjoint hpair,
    fun a ↦ hw a.1⟩

/-- Let `U` be the coproduct of a family `W` in the big fppf site over `S`, and let `z : Z ⟶ U` be a
morphism with affine source. Then `Z` is the disjoint union of finitely many affine open subobjects,
each of which `z` maps to one `W i`. -/
theorem BigFppfOver.exists_finite_affine_decomposition_of_hom_coproduct
    {U : BigFppfOver B S hS} {I : Type u} {W : I → BigFppfOver B S hS}
    (j : ∀ i, W i ⟶ U)
    (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) ≅
      (BigFppfOver.toScheme B S hS).obj U)
    (he : ∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) i ≫ e.hom =
      (BigFppfOver.toScheme B S hS).map (j i))
    (Z : BigFppfOver B S hS) (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z))
    (z : Z ⟶ U) :
    ∃ (σ : Type u) (_ : Finite σ) (k : σ → I) (Z' : σ → BigFppfOver B S hS)
      (p : ∀ a, Z' a ⟶ Z) (w : ∀ a, Z' a ⟶ W (k a)),
      (∀ a, IsAffine ((BigFppfOver.toScheme B S hS).obj (Z' a))) ∧
      (∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p a))) ∧
      (∀ x : (BigFppfOver.toScheme B S hS).obj Z,
        ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p a))) ∧
      (Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
        (Set.range ((BigFppfOver.toScheme B S hS).map (p b)))) ∧
      Nonempty (IsColimit (Cofan.mk ((BigFppfOver.toScheme B S hS).obj Z)
        fun a ↦ (BigFppfOver.toScheme B S hS).map (p a))) ∧
      (∀ a, w a ≫ j (k a) = p a ≫ z) := by
  obtain ⟨σ, hσ, k, Z', p, w, hpimm, hpclosed, hpcov, hpdisj, hpcolim, hpfac⟩ :=
    BigFppfOver.exists_finite_decomposition_of_hom_coproduct j e he Z z
  exact ⟨σ, hσ, k, Z', p, w, fun a ↦ isAffine_of_isOpenImmersion_of_isClosed_range
    ((BigFppfOver.toScheme B S hS).map (p a)) (hpclosed a), hpimm, hpcov, hpdisj, hpcolim, hpfac⟩

/-- Sections of a sheaf over the members of a disjoint open covering have a unique amalgamation. -/
theorem BigFppfOver.existsUnique_section_of_disjoint_openCover
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (BigFppfOver.topology B S hS) F)
    {Z : BigFppfOver B S hS} {σ : Type v} {Z' : σ → BigFppfOver B S hS} (p : ∀ a, Z' a ⟶ Z)
    (hp : ∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p a)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (p b))))
    (x : ∀ a, F.obj (Opposite.op (Z' a))) :
    ∃! t : F.obj (Opposite.op Z), ∀ a, F.map (p a).op t = x a := by
  have hsheaf : (Presieve.ofArrows Z' p).IsSheafFor F :=
    hF.isSheafFor _ (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS p hp hcov)
  rw [Presieve.isSheafFor_arrows_iff] at hsheaf
  refine hsheaf x fun a b V ga gb hg ↦ ?_
  have hmap := congrArg (BigFppfOver.toScheme B S hS).map hg
  rw [Functor.map_comp, Functor.map_comp] at hmap
  by_cases hab : a = b
  · subst hab
    rw [(BigFppfOver.toScheme B S hS).map_injective
      ((cancel_mono ((BigFppfOver.toScheme B S hS).map (p a))).mp hmap)]
  · have hempty : IsEmpty ((BigFppfOver.toScheme B S hS).obj V) := by
      refine ⟨fun v ↦ ?_⟩
      have hv : (BigFppfOver.toScheme B S hS).map (p a)
            ((BigFppfOver.toScheme B S hS).map ga v) =
          (BigFppfOver.toScheme B S hS).map (p b)
            ((BigFppfOver.toScheme B S hS).map gb v) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hmap]
      exact Set.disjoint_left.mp (hdisj hab) ⟨_, rfl⟩ ⟨_, hv.symm⟩
    have := CategoryTheory.Presieve.IsSheaf.subsingleton_obj_of_bot_mem _ hF
      (BigFppfOver.bot_mem_topology V hempty)
    exact Subsingleton.elim _ _

end Site

end AlgebraicGeometry

namespace CategoryTheory

/-- A commutative square of presheaves of types is a pullback square if every compatible pair of
sections is the image of exactly one section of the corner. -/
theorem isPullback_of_existsUnique_app {C : Type w} [Category.{v} C]
    {X₁ X₂ X₃ X₄ : Cᵒᵖ ⥤ Type u}
    {t : X₁ ⟶ X₂} {r : X₂ ⟶ X₄} {l : X₁ ⟶ X₃} {b : X₃ ⟶ X₄}
    (w : t ≫ r = l ≫ b)
    (h : ∀ (V : Cᵒᵖ) (x₂ : X₂.obj V) (x₃ : X₃.obj V), r.app V x₂ = b.app V x₃ →
      ∃! x₁ : X₁.obj V, t.app V x₁ = x₂ ∧ l.app V x₁ = x₃) :
    IsPullback t l r b := by
  have happ : ∀ V, IsIso ((Limits.pullback.lift t l w).app V) := by
    intro V
    have hpb : IsPullback ((Limits.pullback.fst r b).app V) ((Limits.pullback.snd r b).app V)
        (r.app V) (b.app V) :=
      (IsPullback.of_hasPullback r b).map ((evaluation Cᵒᵖ (Type u)).obj V)
    have hfst : ∀ x, (Limits.pullback.fst r b).app V
        ((Limits.pullback.lift t l w).app V x) = t.app V x := fun x ↦ by
      rw [← types_comp_apply ((Limits.pullback.lift t l w).app V), ← NatTrans.comp_app,
        Limits.pullback.lift_fst]
    have hsnd : ∀ x, (Limits.pullback.snd r b).app V
        ((Limits.pullback.lift t l w).app V x) = l.app V x := fun x ↦ by
      rw [← types_comp_apply ((Limits.pullback.lift t l w).app V), ← NatTrans.comp_app,
        Limits.pullback.lift_snd]
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ ?_, fun p ↦ ?_⟩
    · refine (h V (t.app V x) (l.app V x)
        (congrFun (congrArg (fun m ↦ m.app V) w) x)).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩
      · rw [← hfst x, ← hfst y, hxy]
      · rw [← hsnd x, ← hsnd y, hxy]
    · obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ := h V ((Limits.pullback.fst r b).app V p)
        ((Limits.pullback.snd r b).app V p)
        (congrFun (congrArg (fun m ↦ m.app V)
          (Limits.pullback.condition (f := r) (g := b))) p)
      exact ⟨x, Limits.Types.ext_of_isPullback hpb ((hfst x).trans hx₁) ((hsnd x).trans hx₂)⟩
  have : IsIso (Limits.pullback.lift t l w) := NatIso.isIso_of_isIso_app _
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso (Limits.pullback.lift t l w))
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)

/-- The square of `R : h_T ⟶ X`, `P : T ⟶ Z`, `f : X ⟶ Y` and `h : h_Z ⟶ Y` is a pullback square if
every compatible pair of a morphism `h_V ⟶ X` and a morphism `V ⟶ Z` comes from exactly one morphism
`V ⟶ T`. -/
private theorem isPullback_yoneda_map_of_existsUnique {C : Type w} [Category.{v} C]
    {X Y : Cᵒᵖ ⥤ Type v} {f : X ⟶ Y} {Z T : C} {h : yoneda.obj Z ⟶ Y} {R : yoneda.obj T ⟶ X}
    {P : T ⟶ Z} (hw : R ≫ f = yoneda.map P ≫ h)
    (H : ∀ (V : C) (x : yoneda.obj V ⟶ X) (v : V ⟶ Z), x ≫ f = yoneda.map v ≫ h →
      ∃! τ : V ⟶ T, yoneda.map τ ≫ R = x ∧ τ ≫ P = v) :
    IsPullback R (yoneda.map P) f h := by
  refine isPullback_of_existsUnique_app hw ?_
  rintro ⟨V⟩ x v hxv
  have hR (τ : V ⟶ T) :
      R.app (Opposite.op V) τ = x ↔ yoneda.map τ ≫ R = yonedaEquiv.symm x := by
    rw [Equiv.eq_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  obtain ⟨τ, ⟨hτ, hτ'⟩, huniq⟩ := H V (yonedaEquiv.symm x) v (yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    exact hxv))
  exact ⟨τ, ⟨(hR τ).2 hτ, hτ'⟩, fun τ' h' ↦ huniq τ' ⟨(hR τ').1 h'.1, h'.2⟩⟩

end CategoryTheory

namespace AlgebraicGeometry

section Site2

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A disjoint open covering pulls back to a disjoint open covering. -/
theorem BigFppfOver.exists_disjoint_openCover_pullback
    {Z V : BigFppfOver B S hS} {σ : Type v} {Z' : σ → BigFppfOver B S hS} (ι : ∀ a, Z' a ⟶ Z)
    (hιimm : ∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (ι a)))
    (hιcov : ∀ x : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (ι a)))
    (hιdisj : Pairwise fun a b ↦
      Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (ι a)))
        (Set.range ((BigFppfOver.toScheme B S hS).map (ι b))))
    (v : V ⟶ Z) :
    ∃ (V' : σ → BigFppfOver B S hS) (p : ∀ a, V' a ⟶ V) (v' : ∀ a, V' a ⟶ Z' a),
      (∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p a))) ∧
      (∀ a, Set.range ((BigFppfOver.toScheme B S hS).map (p a)) =
        (BigFppfOver.toScheme B S hS).map v ⁻¹'
          Set.range ((BigFppfOver.toScheme B S hS).map (ι a))) ∧
      (∀ x : (BigFppfOver.toScheme B S hS).obj V,
        ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p a))) ∧
      (Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
        (Set.range ((BigFppfOver.toScheme B S hS).map (p b)))) ∧
      (∀ a, v' a ≫ ι a = p a ≫ v) := by
  choose V' p hpimm hprange _hpuniv using fun a : σ ↦ exists_restrict_bigFppfOver V
    ((BigFppfOver.toScheme B S hS).map v ⁻¹ᵁ
      ((BigFppfOver.toScheme B S hS).map (ι a)).opensRange)
  have hrange : ∀ a, Set.range ((BigFppfOver.toScheme B S hS).map (p a)) =
      (BigFppfOver.toScheme B S hS).map v ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map (ι a)) := hprange
  have hsub : ∀ a, Set.range ((BigFppfOver.toScheme B S hS).map (p a ≫ v)) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map (ι a)) := by
    rintro a _ ⟨x, rfl⟩
    have hx : (BigFppfOver.toScheme B S hS).map (p a) x ∈
        Set.range ((BigFppfOver.toScheme B S hS).map (p a)) := ⟨x, rfl⟩
    rw [hrange a] at hx
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    exact hx
  choose v' hv' _ using fun a : σ ↦ BigFppfOver.existsUnique_lift_of_isOpenImmersion
    (ι a) (hιimm a) (p a ≫ v) (hsub a)
  refine ⟨V', p, v', hpimm, hrange, fun x ↦ ?_, fun a b hab ↦ ?_, hv'⟩
  · obtain ⟨a, ha⟩ := hιcov ((BigFppfOver.toScheme B S hS).map v x)
    exact ⟨a, by rw [hrange a]; exact ha⟩
  · change Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (p b)))
    rw [hrange a, hrange b]
    exact Disjoint.preimage _ (hιdisj hab)

/-- Sections of a sheaf that agree on the members of a disjoint open covering are equal. -/
theorem BigFppfOver.section_ext_of_disjoint_openCover
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (BigFppfOver.topology B S hS) F)
    {Z : BigFppfOver B S hS} {σ : Type v} {Z' : σ → BigFppfOver B S hS} (p : ∀ a, Z' a ⟶ Z)
    (hp : ∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p a)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (p b))))
    {t t' : F.obj (Opposite.op Z)}
    (h : ∀ a, F.map (p a).op t = F.map (p a).op t') : t = t' :=
  (BigFppfOver.existsUnique_section_of_disjoint_openCover hF p hp hcov hdisj
    fun a ↦ F.map (p a).op t).unique (fun _ ↦ rfl) fun a ↦ (h a).symm

/-- Morphisms from a representable presheaf to a sheaf that agree on the members of a disjoint open
covering are equal. -/
theorem BigFppfOver.hom_ext_of_disjoint_openCover
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (BigFppfOver.topology B S hS) F)
    {Z : BigFppfOver B S hS} {σ : Type v} {Z' : σ → BigFppfOver B S hS} (p : ∀ a, Z' a ⟶ Z)
    (hp : ∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p a)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
    (hdisj : Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (p a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (p b))))
    {α β : yoneda.obj Z ⟶ F} (h : ∀ a, yoneda.map (p a) ≫ α = yoneda.map (p a) ≫ β) :
    α = β := by
  refine yonedaEquiv.injective
    (BigFppfOver.section_ext_of_disjoint_openCover hF p hp hcov hdisj fun a ↦ ?_)
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, h a]

/-- Let `P : T ⟶ Z` map each member of the covering `κ` of `T` to the member of the disjoint open
covering `ι` of `Z` with the same index. Then the image of `κ a` is the preimage of the image of `ι
a`. -/
theorem BigFppfOver.range_eq_preimage_range_of_disjoint_openCover
    {Z T : BigFppfOver B S hS} {σ : Type v} {Z' T' : σ → BigFppfOver B S hS}
    {ι : ∀ a, Z' a ⟶ Z} {κ : ∀ a, T' a ⟶ T} {q : ∀ a, T' a ⟶ Z' a} {P : T ⟶ Z}
    (hιdisj : Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (ι a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (ι b))))
    (hκcov : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (κ a)))
    (hP : ∀ a, κ a ≫ P = q a ≫ ι a) (a : σ) :
    Set.range ((BigFppfOver.toScheme B S hS).map (κ a)) =
      (BigFppfOver.toScheme B S hS).map P ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map (ι a)) := by
  have hle : ∀ b : σ, Set.range ((BigFppfOver.toScheme B S hS).map (κ b)) ⊆
      (BigFppfOver.toScheme B S hS).map P ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map (ι b)) := by
    rintro b _ ⟨x, rfl⟩
    refine ⟨(BigFppfOver.toScheme B S hS).map (q b) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, hP b]
  refine le_antisymm (hle a) fun y hy ↦ ?_
  obtain ⟨b, hb⟩ := hκcov y
  by_cases hab : b = a
  · exact hab ▸ hb
  · exact ((Set.disjoint_left.mp (hιdisj hab) (hle b hb)) hy).elim

/-- Let the open immersion `κ : T' ⟶ T` be the preimage of `ι : Z' ⟶ Z` under `P : T ⟶ Z`, and let
`T'` represent the base change of `f` to `Z'`. A morphism `τ : V ⟶ T` with the same images in `X`
and `Z` as `t : V ⟶ T'` is `t ≫ κ`. -/
private theorem eq_comp_of_isPullback {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {T T' Z Z' V : BigFppfOver B S hS} {κ : T' ⟶ T} {ι : Z' ⟶ Z} {q : T' ⟶ Z'} {P : T ⟶ Z}
    (hκ : IsOpenImmersion ((BigFppfOver.toScheme B S hS).map κ)) [Mono ι] (hP : κ ≫ P = q ≫ ι)
    (hrange : Set.range ((BigFppfOver.toScheme B S hS).map κ) =
      (BigFppfOver.toScheme B S hS).map P ⁻¹' Set.range ((BigFppfOver.toScheme B S hS).map ι))
    {h : yoneda.obj Z ⟶ Y} {R : yoneda.obj T ⟶ X} {r : yoneda.obj T' ⟶ X}
    (hr : IsPullback r (yoneda.map q) f (yoneda.map ι ≫ h)) (hR : yoneda.map κ ≫ R = r)
    {t : V ⟶ T'} {τ : V ⟶ T} (h₁ : yoneda.map τ ≫ R = yoneda.map t ≫ r)
    (h₂ : τ ≫ P = (t ≫ q) ≫ ι) : τ = t ≫ κ := by
  have hsub : Set.range ((BigFppfOver.toScheme B S hS).map τ) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map κ) := by
    rintro _ ⟨x, rfl⟩
    rw [hrange]
    refine ⟨(BigFppfOver.toScheme B S hS).map (t ≫ q) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, ← h₂, Functor.map_comp,
      Scheme.Hom.comp_apply]
  obtain ⟨ρ, hρ, -⟩ := BigFppfOver.existsUnique_lift_of_isOpenImmersion κ hκ τ hsub
  have hρq : ρ ≫ q = t ≫ q := by
    rw [← cancel_mono ι, Category.assoc, ← hP, ← Category.assoc, hρ, h₂]
  have hρt : ρ = t := yoneda.map_injective (hr.hom_ext
    (by rw [← h₁, ← hR, ← Category.assoc, ← Functor.map_comp, hρ])
    (by rw [← Functor.map_comp, hρq, Functor.map_comp]))
  rw [← hρ, hρt]

/-- Let `T'` represent the base change of `f` to `Z'`. A section of `X` over `V` and a morphism
`V' ⟶ Z'` which agree in `Y` over `V'` give a morphism `V' ⟶ T'`. -/
private theorem exists_lift_of_isPullback {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {T' Z Z' V V' : BigFppfOver B S hS} {ι : Z' ⟶ Z} {q : T' ⟶ Z'} {h : yoneda.obj Z ⟶ Y}
    {r : yoneda.obj T' ⟶ X} (hr : IsPullback r (yoneda.map q) f (yoneda.map ι ≫ h))
    {ξ : yoneda.obj V ⟶ X} {v : V ⟶ Z} (hξ : ξ ≫ f = yoneda.map v ≫ h) {p : V' ⟶ V}
    {v' : V' ⟶ Z'} (hv' : v' ≫ ι = p ≫ v) :
    ∃ t : V' ⟶ T', yoneda.map t ≫ r = yoneda.map p ≫ ξ ∧ t ≫ q = v' := by
  have hw : (yoneda.map p ≫ ξ) ≫ f = yoneda.map v' ≫ yoneda.map ι ≫ h := by
    rw [Category.assoc, hξ, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, hv']
  obtain ⟨t, ht⟩ := yoneda.map_surjective (hr.lift _ _ hw)
  exact ⟨t, by rw [ht, hr.lift_fst],
    yoneda.map_injective (by rw [Functor.map_comp, ht, hr.lift_snd])⟩

open GrothendieckTopology.Subcanonical in
/-- Let `f : X ⟶ Y` be a morphism of sheaves, `h : h_Z ⟶ Y` and `P : T ⟶ Z`. Let `ι` and `κ` be
disjoint open coverings of `Z` and `T` that correspond under `P`. If each `T' a` represents the base
change of `f` to `Z' a`, then `T` represents the base change of `f` to `Z`. -/
theorem isPullback_of_disjoint_openCover
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presieve.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presieve.IsSheaf (BigFppfOver.topology B S hS) Y)
    {f : X ⟶ Y} {Z T : BigFppfOver B S hS} {h : yoneda.obj Z ⟶ Y} {P : T ⟶ Z}
    {σ : Type v} {Z' T' : σ → BigFppfOver B S hS}
    {ι : ∀ a, Z' a ⟶ Z} {κ : ∀ a, T' a ⟶ T} {q : ∀ a, T' a ⟶ Z' a}
    (hιimm : ∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (ι a)))
    (hιcov : ∀ x : (BigFppfOver.toScheme B S hS).obj Z,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (ι a)))
    (hιdisj : Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (ι a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (ι b))))
    (hκimm : ∀ a, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (κ a)))
    (hκcov : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ a, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (κ a)))
    (hκdisj : Pairwise fun a b ↦ Disjoint (Set.range ((BigFppfOver.toScheme B S hS).map (κ a)))
      (Set.range ((BigFppfOver.toScheme B S hS).map (κ b))))
    (hP : ∀ a, κ a ≫ P = q a ≫ ι a)
    {r : ∀ a, yoneda.obj (T' a) ⟶ X}
    (hr : ∀ a, IsPullback (r a) (yoneda.map (q a)) f (yoneda.map (ι a) ≫ h))
    {R : yoneda.obj T ⟶ X} (hR : ∀ a, yoneda.map (κ a) ≫ R = r a) :
    IsPullback R (yoneda.map P) f h := by
  have hιmono : ∀ a, Mono (ι a) := fun a ↦
    (BigFppfOver.toScheme B S hS).mono_of_mono_map
      (inferInstanceAs (Mono ((BigFppfOver.toScheme B S hS).map (ι a))))
  have hκrange := BigFppfOver.range_eq_preimage_range_of_disjoint_openCover
    (ι := ι) (κ := κ) (q := q) (P := P) hιdisj hκcov hP
  have hw : R ≫ f = yoneda.map P ≫ h := by
    refine BigFppfOver.hom_ext_of_disjoint_openCover hY κ hκimm hκcov hκdisj fun a ↦ ?_
    rw [← Category.assoc, hR a, (hr a).w, ← Category.assoc, ← Functor.map_comp, ← hP a,
      Functor.map_comp, Category.assoc]
  refine isPullback_yoneda_map_of_existsUnique hw fun V ξ v hξ ↦ ?_
  obtain ⟨V', p, v', hpimm, -, hpcov, hpdisj, hv'⟩ :=
    BigFppfOver.exists_disjoint_openCover_pullback ι hιimm hιcov hιdisj v
  choose t ht₁ ht₂ using fun a ↦ exists_lift_of_isPullback (hr a) hξ (hv' a)
  obtain ⟨τ, hτ', -⟩ := BigFppfOver.existsUnique_section_of_disjoint_openCover
    (isSheaf_of_isRepresentable (yoneda.obj T)) p hpimm hpcov hpdisj fun a ↦ t a ≫ κ a
  have hτ (a : σ) : p a ≫ τ = t a ≫ κ a := hτ' a
  refine ⟨τ, ⟨BigFppfOver.hom_ext_of_disjoint_openCover hX p hpimm hpcov hpdisj fun a ↦ ?_,
    yoneda.map_injective (BigFppfOver.hom_ext_of_disjoint_openCover
      (isSheaf_of_isRepresentable _) p hpimm hpcov hpdisj fun a ↦ ?_)⟩,
    fun τ' h' ↦ yoneda.map_injective (BigFppfOver.hom_ext_of_disjoint_openCover
      (isSheaf_of_isRepresentable _) p hpimm hpcov hpdisj fun a ↦ ?_)⟩
  · rw [← Category.assoc, ← Functor.map_comp, hτ a, Functor.map_comp, Category.assoc, hR a, ht₁ a]
  · rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, hτ a, Category.assoc, hP a,
      ← Category.assoc, ht₂ a, hv' a]
  · rw [← Functor.map_comp, ← Functor.map_comp, hτ a]
    congr 1
    exact eq_comp_of_isPullback (hκimm a) (hP a) (hκrange a) (hr a) (hR a)
      (by rw [Functor.map_comp, Category.assoc, h'.1, ht₁ a])
      (by rw [Category.assoc, h'.2, ht₂ a, hv' a])

/-- If the base change of `f` to the affine scheme `W` is affine, then so is its base change to an
affine scheme `Z` over `W`. -/
private theorem exists_affine_isPullback_comp {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {W Z : BigFppfOver B S hS} (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z)) (w : Z ⟶ W) {g : yoneda.obj W ⟶ Y}
    (h : ∃ (V : BigFppfOver B S hS) (q : V ⟶ W) (r : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsPullback r (yoneda.map q) f g) :
    ∃ (V : BigFppfOver B S hS) (q : V ⟶ Z) (r : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        IsPullback r (yoneda.map q) f (yoneda.map w ≫ g) := by
  obtain ⟨V, q, r, hV, hsq⟩ := h
  have : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map q) :=
    isAffineHom_of_isAffine _
  exact ⟨Limits.pullback q w, Limits.pullback.snd q w, yoneda.map (Limits.pullback.fst q w) ≫ r,
    IsAffine.of_isIso (Limits.PreservesPullback.iso (BigFppfOver.toScheme B S hS) q w).hom,
    ((IsPullback.of_hasPullback q w).map yoneda).paste_horiz hsq⟩

/-- Let `U` be the disjoint union of affine schemes `W i` and let `g : h_U ⟶ Y`. If the base change
of `f : X ⟶ Y` to each `W i` is affine, then its base change along `g` is an affine morphism. -/
theorem Space.isAffineHom_pullback_snd_of_coproduct_affine_atlas
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presieve.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presieve.IsSheaf (BigFppfOver.topology B S hS) Y)
    {f : X ⟶ Y} {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    {I : Type u} {W : I → BigFppfOver B S hS} {j : ∀ i, W i ⟶ U}
    (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) ≅
      (BigFppfOver.toScheme B S hS).obj U)
    (he : ∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) i ≫ e.hom =
      (BigFppfOver.toScheme B S hS).map (j i))
    (hWaff : ∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (W i)))
    (hW : ∀ i, ∃ (V : BigFppfOver B S hS) (q : V ⟶ W i) (r : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        IsPullback r (yoneda.map q) f (yoneda.map (j i) ≫ g)) :
    Space.IsAffineHom B S hS (Limits.pullback.snd f g) := by
  intro Z₀ g'
  obtain ⟨z, rfl⟩ := yoneda.map_surjective g'
  obtain ⟨σ, hσ, k, Z', p, w, hZ'aff, hpimm, hpcov, hpdisj, -, hpw⟩ :=
    BigFppfOver.exists_finite_affine_decomposition_of_hom_coproduct j e he
      ((BigAffineFppf.inclusion B S hS).obj Z₀) Z₀.property z
  have hbot a : yoneda.map (w a) ≫ yoneda.map (j (k a)) ≫ g =
      yoneda.map (p a) ≫ yoneda.map z ≫ g := by
    rw [← Category.assoc, ← Functor.map_comp, hpw a, Functor.map_comp, Category.assoc]
  choose T' q' r' hT'aff hT'sq using fun a ↦
    hbot a ▸ exists_affine_isPullback_comp (hWaff _) (hZ'aff a) (w a) (hW (k a))
  obtain ⟨T, κ, e', he', hdesc⟩ := BigFppfOver.exists_coproduct_of_mk_le_aleph0
    (Cardinal.mk_le_aleph0 (α := σ)) T'
  obtain ⟨hκimm, hκcov, hκdisj⟩ := isOpenImmersion_cover_disjoint_of_iso_sigma e' he'
  have hTaff : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := IsAffine.of_isIso e'.inv
  obtain ⟨P, hP⟩ := hdesc fun a ↦ q' a ≫ p a
  obtain ⟨R₀, hR₀, -⟩ := BigFppfOver.existsUnique_section_of_disjoint_openCover hX κ hκimm
    hκcov hκdisj fun a ↦ yonedaEquiv (r' a)
  have hR : ∀ a, yoneda.map (κ a) ≫ yonedaEquiv.symm R₀ = r' a := fun a ↦
    yonedaEquiv.injective (by rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, hR₀ a])
  have hfinal : IsPullback (yonedaEquiv.symm R₀) (yoneda.map P) f (yoneda.map z ≫ g) :=
    isPullback_of_disjoint_openCover hX hY hpimm hpcov hpdisj hκimm hκcov hκdisj hP hT'sq hR
  exact ⟨⟨T, hTaff⟩, _, P, IsPullback.of_right' hfinal (IsPullback.of_hasPullback f g)⟩

/-- **Stacks 03WG, (3) ⟹ (4).** If the base change of `f : X ⟶ Y` to every affine étale chart of `Y`
is affine, then `f` is affine over some surjective étale chart of `Y`. -/
theorem Space.exists_etaleChart_isAffineHom_of_isEtale_affine
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (h₃ : ∀ (V : BigAffineFppf B S hS)
      (c : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj V) ⟶ Y),
      Space.IsEtale B S hS c →
        ∃ (V' : BigAffineFppf B S hS)
          (a : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj V') ⟶ X)
          (b : (BigAffineFppf.inclusion B S hS).obj V' ⟶
            (BigAffineFppf.inclusion B S hS).obj V),
          IsPullback a (yoneda.map b) f c) :
    ∃ (V : BigFppfOver B S hS) (c : yoneda.obj V ⟶ Y),
      Space.IsSurjective B S hS c ∧ Space.IsEtale B S hS c ∧
        Space.IsAffineHom B S hS (Limits.pullback.snd f c) := by
  obtain ⟨U, gc, I, W, j, e, hgcS, hgcE, hWaff, hje, -, hjetale, -⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS Y hY
  refine ⟨U, gc, Space.isSurjective_of_presheafSurjective B S hS gc hgcS,
    Space.isEtale_of_presheaf_etale B S hS hgcE, ?_⟩
  refine Space.isAffineHom_pullback_snd_of_coproduct_affine_atlas
    ((isSheaf_iff_isSheaf_of_type _ _).1 hX.isSheaf)
    ((isSheaf_iff_isSheaf_of_type _ _).1 hY.isSheaf) e hje hWaff fun i ↦ ?_
  obtain ⟨V', a, b, hsq⟩ := h₃ ⟨W i, hWaff i⟩ (yoneda.map (j i) ≫ gc)
    (Space.isEtale_of_presheaf_etale B S hS (hjetale i))
  exact ⟨(BigAffineFppf.inclusion B S hS).obj V', b, a, V'.property, hsq⟩

end Site2

end AlgebraicGeometry

end
