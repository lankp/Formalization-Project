/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentabilityCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocus

/-!
# Representability with the covering

A representable presheaf on the big fppf site over `S` with a Zariski covering by representable open
subfunctors is represented by an object of the site which they cover by open immersions.

## Main results

* `CategoryTheory.Subfunctor.exists_mem_range_app_of_sigmaDesc`: a section of a coproduct of
  presheaves maps into the range of one of the components.
* `AlgebraicGeometry.exists_representing_cover_of_isRepresentable`: the representing object and its
  covering.
* `AlgebraicGeometry.exists_representing_cover_over_of_isRepresentable`,
  `AlgebraicGeometry.exists_representing_cover_over_of_zariskiCover`: the same over an object `T` of
  the site.
* `AlgebraicGeometry.isPullback_of_representing_cover_over`: a member of the covering is the base
  change of the representing object if the subfunctor is.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- A section of a coproduct of presheaves maps under `Sigma.desc f` into the range of one of the `f
i`. -/
theorem exists_mem_range_app_of_sigmaDesc {I : Type*} {G : I → Cᵒᵖ ⥤ Type w}
    (f : ∀ i, G i ⟶ F) [HasCoproduct G] (c : Cᵒᵖ) (t : (∐ G).obj c) :
    ∃ i, (Sigma.desc f).app c t ∈ Set.range ((f i).app c) := by
  have hfac : (Sigma.desc fun i ↦ lift (f i) (le_iSup (fun j ↦ range (f j)) i)) ≫
      (⨆ i, range (f i)).ι = Sigma.desc f :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc_assoc, lift_ι, Sigma.ι_comp_desc]
  have hmem : (Sigma.desc f).app c t ∈ (⨆ i, range (f i)).obj c := by
    rw [← hfac]
    exact ((Sigma.desc fun i ↦ lift (f i) (le_iSup (fun j ↦ range (f j)) i)).app c t).property
  simpa [iSup_obj] using hmem

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The covering of a representing object -/

/-- Morphisms `g i : X i ⟶ Y` of the site which are jointly locally surjective for the fppf topology
are jointly surjective on points. -/
private theorem exists_mem_range_of_isLocallySurjective {ι : Type u} {X : ι → BigFppfOver B S hS}
    {Y : BigFppfOver B S hS} (g : ∀ i, X i ⟶ Y)
    (hg : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ yoneda.map (g i))) (y : (BigFppfOver.toScheme B S hS).obj Y) :
    ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  have hR := Presheaf.imageSieve_mem (BigFppfOver.topology B S hS)
    (Sigma.desc fun i ↦ yoneda.map (g i)) (U := op Y) (𝟙 Y)
  obtain ⟨c, h, ⟨t, ht⟩, z, hz⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS hR y
  obtain ⟨i, hi⟩ := Subfunctor.exists_mem_range_app_of_sigmaDesc _ (op c) t
  rw [ht] at hi
  obtain ⟨m, hm⟩ := hi
  have hm' : m ≫ g i = h := by
    simpa only [yoneda_obj_obj, yoneda_map_app, yoneda_obj_map, Quiver.Hom.unop_op,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Category.comp_id] using hm
  refine ⟨i, (BigFppfOver.toScheme B S hS).map m z, ?_⟩
  rwa [← Scheme.Hom.comp_apply, ← Functor.map_comp, hm']

/-- Let `F` be a representable presheaf on the big fppf site over `S` with a jointly locally
surjective family of open immersions `f i : yoneda.obj (X i) ⟶ F`.  Then `F` is represented by an
object `Y` of the site, and the `f i` correspond to jointly surjective open immersions `g i : X i ⟶
Y`. -/
theorem exists_representing_cover_of_isRepresentable
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {ι : Type u} {X : ι → BigFppfOver B S hS}
    (f : ∀ i, yoneda.obj (X i) ⟶ F) (hf : ∀ i, Space.IsOpenImmersion B S hS (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f))
    (hrep : F.IsRepresentable) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (g : ∀ i, X i ⟶ Y),
      (∀ i, f i ≫ e.hom = yoneda.map (g i)) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i))) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj Y,
        ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  let e : F ≅ yoneda.obj F.reprX := F.reprW.symm
  have hg (i : ι) : yoneda.map (yoneda.preimage (f i ≫ e.hom)) = f i ≫ e.hom :=
    yoneda.map_preimage _
  refine ⟨F.reprX, e, fun i ↦ yoneda.preimage (f i ≫ e.hom), fun i ↦ (hg i).symm, fun i ↦ ?_,
    exists_mem_range_of_isLocallySurjective B S hS _ ?_⟩
  · have h : Space.IsOpenImmersion B S hS (yoneda.map (yoneda.preimage (f i ≫ e.hom))) := by
      rw [hg]
      exact MorphismProperty.RespectsIso.postcomp _ e.hom (f i) (hf i)
    exact MorphismProperty.of_relative_map (F := yoneda)
      (P := (@AlgebraicGeometry.IsOpenImmersion.{u}).inverseImage (BigFppfOver.toScheme B S hS)) h
  · have hd : (Sigma.desc fun i ↦ yoneda.map (yoneda.preimage (f i ≫ e.hom))) =
        Sigma.desc f ≫ e.hom :=
      Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, hg]
    rw [hd]
    infer_instance

/-- Let `F` be a representable presheaf over `yoneda.obj T` with a jointly locally surjective family
of open immersions `f i : yoneda.obj (X i) ⟶ F`.  Then `F` is represented by an object `Y` over `T`,
and the `f i` correspond to jointly surjective open immersions `g i : X i ⟶ Y` over `T`. -/
theorem exists_representing_cover_over_of_isRepresentable
    {T : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : F ⟶ yoneda.obj T)
    {ι : Type u} {X : ι → BigFppfOver B S hS}
    (f : ∀ i, yoneda.obj (X i) ⟶ F) (hf : ∀ i, Space.IsOpenImmersion B S hS (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f))
    (hrep : F.IsRepresentable) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (p : Y ⟶ T) (g : ∀ i, X i ⟶ Y),
      e.inv ≫ π = yoneda.map p ∧
      (∀ i, f i ≫ e.hom = yoneda.map (g i)) ∧
      (∀ i, yoneda.map (g i ≫ p) = f i ≫ π) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i))) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj Y,
        ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  obtain ⟨Y, e, g, hfg, hgopen, hgcov⟩ :=
    exists_representing_cover_of_isRepresentable B S hS f hf hsurj hrep
  refine ⟨Y, e, yoneda.preimage (e.inv ≫ π), g, (yoneda.map_preimage _).symm, hfg,
    fun i ↦ ?_, hgopen, hgcov⟩
  rw [Functor.map_comp, ← hfg, yoneda.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]

/-- Let `F` over `yoneda.obj T` be represented by `p : Y ⟶ T`, and let `f : yoneda.obj V ⟶ F`
correspond to `g : V ⟶ Y`.  If `f` is the base change of `u : T' ⟶ T`, then `g` is the base change
of `u` along `p`. -/
theorem isPullback_of_representing_cover_over
    {T T' Y V : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {π : F ⟶ yoneda.obj T} {e : F ≅ yoneda.obj Y} {p : Y ⟶ T}
    (hp : e.inv ≫ π = yoneda.map p) {f : yoneda.obj V ⟶ F} {g : V ⟶ Y}
    (hfg : f ≫ e.hom = yoneda.map g) {q : V ⟶ T'} {u : T' ⟶ T}
    (hpb : IsPullback f (yoneda.map q) π (yoneda.map u)) :
    IsPullback g q p u := by
  have h0 : IsPullback (f ≫ e.hom) (yoneda.map q) (e.inv ≫ π) (yoneda.map u) :=
    hpb.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  rw [hfg, hp] at h0
  exact IsPullback.of_map_of_faithful yoneda h0

/-- The square of schemes given by `AlgebraicGeometry.isPullback_of_representing_cover_over` is
cartesian. -/
theorem isPullback_toScheme_of_representing_cover_over
    {T T' Y V : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {π : F ⟶ yoneda.obj T} {e : F ≅ yoneda.obj Y} {p : Y ⟶ T}
    (hp : e.inv ≫ π = yoneda.map p) {f : yoneda.obj V ⟶ F} {g : V ⟶ Y}
    (hfg : f ≫ e.hom = yoneda.map g) {q : V ⟶ T'} {u : T' ⟶ T}
    (hpb : IsPullback f (yoneda.map q) π (yoneda.map u)) :
    IsPullback ((BigFppfOver.toScheme B S hS).map g) ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map p) ((BigFppfOver.toScheme B S hS).map u) :=
  (isPullback_of_representing_cover_over B S hS hp hfg hpb).map (BigFppfOver.toScheme B S hS)

/-! ### Zariski coverings of a sheaf over an object of the site -/

/-- Let `F` be a sheaf over `yoneda.obj T` with a jointly locally surjective family of open
immersions `f i : yoneda.obj (X i) ⟶ F`, such that every scheme covered by open immersions from the
`X i` lies in the site.  Then `F` is represented by an object `Y` over `T`, and the `f i` correspond
to jointly surjective open immersions `g i : X i ⟶ Y` over `T`. -/
theorem exists_representing_cover_over_of_zariskiCover
    {T : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) (π : F ⟶ yoneda.obj T)
    {ι : Type u} (X : ι → BigFppfOver B S hS) (f : ∀ i, yoneda.obj (X i) ⟶ F)
    (hf : ∀ i, Space.IsOpenImmersion B S hS (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f))
    (hcontains : ∀ (Z : Scheme.{u})
      (k : ∀ i, (BigFppfOver.toScheme B S hS).obj (X i) ⟶ Z), (∀ i, IsOpenImmersion (k i)) →
      (∀ z : Z, ∃ i, z ∈ Set.range (k i)) → B.Contains Z) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (p : Y ⟶ T) (g : ∀ i, X i ⟶ Y),
      e.inv ≫ π = yoneda.map p ∧
      (∀ i, f i ≫ e.hom = yoneda.map (g i)) ∧
      (∀ i, yoneda.map (g i ≫ p) = f i ≫ π) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i))) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj Y,
        ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  obtain ⟨Z, q, k, hk, -, hcov, hiso⟩ :=
    exists_scheme_of_zariskiCover B S hS hF X f hf hsurj
  exact exists_representing_cover_over_of_isRepresentable B S hS π f hf hsurj
    (Functor.IsRepresentable.mk' (hiso (hcontains Z k hk hcov)).some.symm)

end AlgebraicGeometry

end
