/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseCoveringSieveStepOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ZariskiCoverSizeBound
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine

/-!
# Descent along covering sieves: reduction to one flat morphism of affines

A covering sieve of an affine object of the big fppf site of `S` contains finitely many
morphisms with affine source, flat and locally of finite presentation, whose images cover the
object.  Their coproduct is a surjective flat morphism of affine objects, and effective descent
along it implies effective descent along the sieve.

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_affine_mem_of_mem_topology`
* `AlgebraicGeometry.BigFppfOver.exists_affine_cover_of_mem_topology`
* `AlgebraicGeometry.Space.coveringSieveBody_affineBase_of_affineFlatSource`

## References

* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For every point `x` of `a`, a covering sieve of `a` contains a morphism with affine source, flat
and locally of finite presentation, whose image contains `x`. -/
theorem _root_.AlgebraicGeometry.BigFppfOver.exists_affine_mem_of_mem_topology
    (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {a : BigFppfOver B S hS} {T : Sieve a}
    (hT : T ∈ BigFppfOver.topology B S hS a) (x : (BigFppfOver.toScheme B S hS).obj a) :
    ∃ (V : BigFppfOver B S hS) (v : V ⟶ a),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ T v ∧
        Flat ((BigFppfOver.toScheme B S hS).map v) ∧
        LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map v) ∧
        x ∈ Set.range ((BigFppfOver.toScheme B S hS).map v).base := by
  obtain ⟨c, q, hqT, hqf, hqp, y, hy⟩ := BigFppfOver.exists_mem_of_mem_topology B S hS hT x
  have hytop : y ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj c).Opens) := trivial
  rw [← iSup_affineOpens_eq_top] at hytop
  obtain ⟨Uo, hUo⟩ := TopologicalSpace.Opens.mem_iSup.1 hytop
  obtain ⟨V, u, hu, hurange, hVaff⟩ := BigFppfOver.exists_affineOpen_restrict B S hS c Uo
  have _ := hu
  have _ := hqf
  have _ := hqp
  refine ⟨V, u ≫ q, hVaff, T.downward_closed hqT u, ?_, ?_, ?_⟩
  · rw [Functor.map_comp]; infer_instance
  · rw [Functor.map_comp]; infer_instance
  · have hyu : y ∈ Set.range ((BigFppfOver.toScheme B S hS).map u).base := by
      rw [hurange]; exact hUo
    obtain ⟨z, hz⟩ := hyu
    exact ⟨z, by rw [Functor.map_comp, Scheme.Hom.comp_apply, hz, hy]⟩

/-- Finitely many affine objects over `a`, flat and locally of finite presentation, whose images
cover `a`, have a coproduct `c` in the site.  It is affine, and `c ⟶ a` is surjective, flat and
locally of finite presentation. -/
theorem _root_.AlgebraicGeometry.BigFppfOver.exists_affine_coproduct_hom {σ : Type u} [Finite σ]
    {a : BigFppfOver B S hS} (V : σ → BigFppfOver B S hS) (v : ∀ x, V x ⟶ a)
    (hV : ∀ x, IsAffine ((BigFppfOver.toScheme B S hS).obj (V x)))
    (hflat : ∀ x, Flat ((BigFppfOver.toScheme B S hS).map (v x)))
    (hlfp : ∀ x, LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map (v x)))
    (hcov : ⋃ x, Set.range ((BigFppfOver.toScheme B S hS).map (v x)).base = Set.univ) :
    ∃ (c : BigFppfOver B S hS) (inj : ∀ x, V x ⟶ c) (p : c ⟶ a),
      IsAffine ((BigFppfOver.toScheme B S hS).obj c) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map p) ∧
      Flat ((BigFppfOver.toScheme B S hS).map p) ∧
      LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) ∧
      (∀ x, _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (inj x))) ∧
      (∀ y : (BigFppfOver.toScheme B S hS).obj c,
        ∃ x, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (inj x)).base) ∧
      ∀ x, inj x ≫ p = v x := by
  obtain ⟨c, inj, e, he, hdesc⟩ :=
    BigFppfOver.exists_coproduct_of_mk_le_aleph0 (σ := σ) Cardinal.mk_le_aleph0 V
  obtain ⟨p, hp⟩ := hdesc v
  have key : (BigFppfOver.toScheme B S hS).map p =
      e.inv ≫ Sigma.desc fun x ↦ (BigFppfOver.toScheme B S hS).map (v x) := by
    rw [Iso.eq_inv_comp]
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    rw [← Category.assoc, he x, Sigma.ι_comp_desc, ← Functor.map_comp, hp x]
  have _ : Surjective (Sigma.desc fun x ↦ (BigFppfOver.toScheme B S hS).map (v x)) :=
    Surjective.sigmaDesc_of_union_range_eq_univ hcov
  have _ : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have _ : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have _ : Flat (Sigma.desc fun x ↦ (BigFppfOver.toScheme B S hS).map (v x)) :=
    IsZariskiLocalAtSource.sigmaDesc hflat
  have _ : LocallyOfFinitePresentation
      (Sigma.desc fun x ↦ (BigFppfOver.toScheme B S hS).map (v x)) :=
    IsZariskiLocalAtSource.sigmaDesc hlfp
  refine ⟨c, inj, p, .of_isIso e.inv, key ▸ inferInstance, key ▸ inferInstance,
    key ▸ inferInstance, fun x ↦ he x ▸ inferInstance, fun y ↦ ?_, hp⟩
  obtain ⟨⟨x, w⟩, hw⟩ := (AlgebraicGeometry.sigmaMk _).surjective (e.inv y)
  exact ⟨x, w, by
    rw [← he x, Scheme.Hom.comp_apply, ← AlgebraicGeometry.sigmaMk_mk, hw,
      Scheme.inv_hom_apply]⟩

/-- A covering sieve of an affine object `a` contains the restrictions of a surjective flat morphism
`p : c ⟶ a`, locally of finite presentation and with affine source, to finitely many open subschemes
that cover `c`. -/
theorem _root_.AlgebraicGeometry.BigFppfOver.exists_affine_cover_of_mem_topology
    {a : BigFppfOver B S hS} (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a)) {T : Sieve a}
    (hT : T ∈ BigFppfOver.topology B S hS a) :
    ∃ (σ : Type u) (_ : Finite σ) (V : σ → BigFppfOver B S hS) (c : BigFppfOver B S hS)
      (inj : ∀ x, V x ⟶ c) (p : c ⟶ a),
      IsAffine ((BigFppfOver.toScheme B S hS).obj c) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map p) ∧
      Flat ((BigFppfOver.toScheme B S hS).map p) ∧
      LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) ∧
      (∀ x, _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (inj x))) ∧
      (∀ y : (BigFppfOver.toScheme B S hS).obj c,
        ∃ x, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (inj x)).base) ∧
      ∀ x, T (inj x ≫ p) := by
  choose V v hVaff hvT hvflat hvlfp hvmem using
    fun x ↦ BigFppfOver.exists_affine_mem_of_mem_topology B S hS hT x
  obtain ⟨t, ht⟩ := (CompactSpace.isCompact_univ
    (X := (BigFppfOver.toScheme B S hS).obj a)).elim_finite_subcover
      (fun x ↦ Set.range ((BigFppfOver.toScheme B S hS).map (v x)).base)
      (fun x ↦ have := hvflat x; have := hvlfp x
        ((BigFppfOver.toScheme B S hS).map (v x)).isOpenMap.isOpen_range)
      fun x _ ↦ Set.mem_iUnion.2 ⟨x, hvmem x⟩
  obtain ⟨c, inj, p, hc, hs, hf, hlfp, hinj, hcov, hp⟩ :=
    BigFppfOver.exists_affine_coproduct_hom (σ := {x // x ∈ t}) (fun x ↦ V x) (fun x ↦ v x)
      (fun x ↦ hVaff x) (fun x ↦ hvflat x) (fun x ↦ hvlfp x) <| Set.eq_univ_of_univ_subset <|
        ht.trans (Set.iUnion₂_subset fun x hx ↦ Set.subset_iUnion_of_subset ⟨x, hx⟩ subset_rfl)
  exact ⟨_, inferInstance, _, c, inj, p, hc, hs, hf, hlfp, hinj, hcov, fun x ↦ hp x ▸ hvT x⟩

/-- Let `f : X ⟶ Y` be a morphism of sheaves and `h : h_c ⟶ Y`.  If `X ×[Y] h_V ⟶ h_V` has `P` for
each member `V` of a finite open covering of `c`, then `X ×[Y] h_c` is representable. -/
theorem isRepresentable_pullback_of_finite_openCover {P : MorphismProperty Scheme.{u}}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) {c : BigFppfOver B S hS}
    (h : yoneda.obj c ⟶ Y) {σ : Type u} [Finite σ] {V : σ → BigFppfOver B S hS}
    {inj : ∀ x, V x ⟶ c}
    (hinj : ∀ x, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (inj x)))
    (hcov : ∀ y : (BigFppfOver.toScheme B S hS).obj c,
      ∃ x, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (inj x)).base)
    (hP : ∀ x, (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.snd f (yoneda.map (inj x) ≫ h))) :
    (pullback f h).IsRepresentable := by
  choose W pr k hpb _ using fun x ↦ exists_isPullback_restrict_of_presheaf f h (inj x) (hP x)
  have _ := Fintype.ofFinite σ
  refine isRepresentable_of_zariskiCover_of_size_le B S hS
    (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY)
    (Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff)
    (μ := Finset.univ.sup fun x ↦ ((BigFppfOver.toScheme B S hS).obj (W x)).size) ?_ W
    (fun x ↦ Finset.le_sup (f := fun x ↦ ((BigFppfOver.toScheme B S hS).obj (W x)).size)
      (Finset.mem_univ x)) k
    (fun x ↦ isOpenImmersion_of_isPullback_yoneda_map B S hS (hinj x) (hpb x))
    (isLocallySurjective_sigmaDesc_of_openCover B S hS hinj hcov hpb)
  exact (Finset.sup_lt_iff (bot_le.trans_lt B.aleph0_lt_cutoff)).2 fun x _ ↦ (W x).left.property

/-- Let `P` be a property that is Zariski local on the target and descends along surjective flat
morphisms locally of finite presentation.  Effective descent for `P` along the covering sieves of
affine objects holds if it holds along the surjective flat morphisms of affine objects that are
locally of finite presentation.  See [Stacks, Tag 02W3]. -/
theorem coveringSieveBody_affineBase_of_affineFlatSource {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (p : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c) →
        Surjective ((BigFppfOver.toScheme B S hS).map p) →
        Flat ((BigFppfOver.toScheme B S hS).map p) →
        LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) →
        QuasiCompact ((BigFppfOver.toScheme B S hS).map p) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.snd f (yoneda.map p ≫ h)) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)) :
    ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.snd f (yoneda.map q ≫ h))) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  intro X Y f hX hY a h T ha hTmem hall
  obtain ⟨σ, _, V, c, inj, p, hc, hps, hpf, hpp, hinj, hcov, hT⟩ :=
    BigFppfOver.exists_affine_cover_of_mem_topology ha hTmem
  have hrep := isRepresentable_pullback_of_finite_openCover f hX hY (yoneda.map p ≫ h) hinj hcov
    fun x ↦ presheaf_pullback_snd_of_eq (by rw [Functor.map_comp, Category.assoc])
      (hall (inj x ≫ p) (hT x))
  exact H f hX hY h p ha hc hps hpf hpp inferInstance
    (presheaf_of_coveringSieve_of_descendsAlong (yoneda.map p ≫ h)
      (relativelyRepresentable_pullback_snd f (yoneda.map p ≫ h) hrep)
      ((BigFppfOver.topology B S hS).pullback_stable p hTmem) fun _ q hq ↦
        presheaf_pullback_snd_of_eq (by rw [Functor.map_comp, Category.assoc]) (hall (q ≫ p) hq))

end AlgebraicGeometry.Space
