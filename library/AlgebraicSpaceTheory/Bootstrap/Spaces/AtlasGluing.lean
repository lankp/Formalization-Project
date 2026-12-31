/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FlatRelationQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluingBySize
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Atlases of bounded size

The size of a scheme bounds the schemes over it that a big fppf site contains.  This file glues
algebraic spaces with atlases of bounded size along open subspaces.

## Main definitions

* `AlgebraicGeometry.HasAtlasOfSizeLE`: an algebraic space with an étale atlas of size at most `κ`.

## Main results

* `AlgebraicGeometry.HasAtlasOfSizeLE.of_openCover`: a sheaf that is covered by at most `κ` open
  subsheaves with étale atlases of size at most `κ` has such an atlas.
* `DCAG.Groupoids.sieveOfSection_iSup_range_mem`: for a covering `U' i ⟶ U`, the quotient sheaves of
  the restrictions of a relation on `U` cover its quotient sheaf.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02WR
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u v w

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Atlases of bounded size -/

/-- A representable morphism of presheaves that is locally surjective is surjective. -/
private theorem presheaf_surjective_of_isLocallySurjective
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : G ⟶ F}
    (hrep : yoneda.relativelyRepresentable f)
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f := by
  let _ := hsurj
  let _ : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hrep fun V ξ ↦ ?_
  change _root_.AlgebraicGeometry.Surjective
    ((BigFppfOver.toScheme B S hS).map (hrep.snd ξ))
  refine (surjective_iff _).2 fun y ↦ ?_
  obtain ⟨W, h, ⟨t, ht⟩, -, -, z, hz⟩ := BigFppfOver.exists_mem_of_mem_topology B S hS
    (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) f (yonedaEquiv ξ)) y
  have hcomm : yonedaEquiv.symm t ≫ f = yoneda.map h ≫ ξ := yonedaEquiv.injective <| by
    rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
  refine ⟨((BigFppfOver.toScheme B S hS).map
    (hrep.lift (yonedaEquiv.symm t) h hcomm)).base z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp,
    Functor.relativelyRepresentable.lift_snd]
  exact hz

/-- An algebraic space with a surjective étale morphism from a scheme of size at most `κ` in the
site. -/
def HasAtlasOfSizeLE (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (κ : Cardinal.{u}) : Prop :=
  IsAlgebraicSpace B S hS F ∧ ∃ (W : BigFppfOver B S hS) (a : yoneda.obj W ⟶ F),
    (MorphismProperty.inverseImage @Surjective.{u} (BigFppfOver.toScheme B S hS)).presheaf a ∧
    (MorphismProperty.inverseImage @Etale.{u} (BigFppfOver.toScheme B S hS)).presheaf a ∧
    ((BigFppfOver.toScheme B S hS).obj W).size ≤ κ

/-- A presheaf isomorphic to an algebraic space with an atlas of size at most `κ` has such an
atlas. -/
theorem HasAtlasOfSizeLE.of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {κ : Cardinal.{u}}
    (h : HasAtlasOfSizeLE G κ) (e : F ≅ G) : HasAtlasOfSizeLE F κ := by
  obtain ⟨hG, W, a, ha, ha', hW⟩ := h
  exact ⟨isAlgebraicSpace_of_iso B S hS e hG, W, a ≫ e.inv,
    MorphismProperty.RespectsIso.postcomp _ e.inv a ha,
    MorphismProperty.RespectsIso.postcomp _ e.inv a ha', hW⟩

/-- The bound on the size of an atlas may be enlarged. -/
theorem HasAtlasOfSizeLE.mono {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {κ μ : Cardinal.{u}}
    (h : HasAtlasOfSizeLE F κ) (hκ : κ ≤ μ) : HasAtlasOfSizeLE F μ :=
  ⟨h.1, h.2.imp fun _ ↦ Exists.imp fun _ ha ↦ ⟨ha.1, ha.2.1, ha.2.2.trans hκ⟩⟩

/-- Let `κ` be an infinite cardinal below the bound of the site.  At most `κ` schemes of size at
most `κ` have a coproduct of size at most `κ` in the site, which they cover by open immersions. -/
theorem exists_isColimit_cofan_of_size_le {I : Type u} (W : I → BigFppfOver B S hS)
    {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκ' : κ < B.cutoff) (hI : #I ≤ κ)
    (hW : ∀ i, ((BigFppfOver.toScheme B S hS).obj (W i)).size ≤ κ) :
    ∃ (V : BigFppfOver B S hS) (j : ∀ i, W i ⟶ V), Nonempty (IsColimit (Cofan.mk V j)) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i))) ∧
      (∀ x : (BigFppfOver.toScheme B S hS).obj V,
        ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (j i))) ∧
      ((BigFppfOver.toScheme B S hS).obj V).size ≤ κ := by
  let Y (i : I) : Scheme.{u} := (BigFppfOver.toScheme B S hS).obj (W i)
  have hY : (∐ Y).size ≤ κ := schemeSize_coproduct_le Y κ hκ hI hW
  let V₀ : B.Schemes := B.obj (hY.trans_lt hκ')
  let V : BigFppfOver B S hS :=
    Over.mk (ObjectProperty.homMk (Sigma.desc fun i ↦ (W i).hom.hom) : V₀ ⟶ B.obj hS)
  let j (i : I) : W i ⟶ V := Over.homMk (ObjectProperty.homMk (Sigma.ι Y i))
    (ObjectProperty.hom_ext _ (Sigma.ι_comp_desc _ _))
  have hc : IsColimit (Cofan.mk V j) := by
    refine isColimitOfReflects (BigFppfOver.toScheme B S hS)
      ((Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_)
    exact coproductIsCoproduct Y
  refine ⟨V, j, ⟨hc⟩, fun i ↦ (inferInstance : IsOpenImmersion (Sigma.ι Y i)), fun x ↦ ?_, hY⟩
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover Y).exists_eq x
  exact ⟨i, y, hy⟩

/-- A property of schemes that is Zariski local at the source may be checked for a representable
morphism `b : V ⟶ F` on an open cover of the scheme `V`. -/
theorem presheaf_of_forall_yoneda_map_comp (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {V : BigFppfOver B S hS}
    {b : yoneda.obj V ⟶ F} (hb : yoneda.relativelyRepresentable b) {I : Type u}
    {W : I → BigFppfOver B S hS} (j : ∀ i, W i ⟶ V)
    (hj : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i)))
    (hjV : ∀ x : (BigFppfOver.toScheme B S hS).obj V,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (j i)))
    (h : ∀ i, (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (j i) ≫ b)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf b := by
  let T₀ := BigFppfOver.toScheme B S hS
  have : (P.inverseImage T₀).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hb fun T g ↦ ?_
  let f : hb.pullback g ⟶ V := yoneda.preimage (hb.fst g)
  have hf : IsPullback (yoneda.map f) (yoneda.map (hb.snd g)) b g := by
    rw [yoneda.map_preimage]
    exact hb.isPullback g
  have hp (i : I) := IsPullback.of_hasPullback f (j i)
  have hmem : Presieve.ofArrows (fun i ↦ T₀.obj (pullback f (j i)))
      (fun i ↦ T₀.map (pullback.fst f (j i))) ∈ Scheme.zariskiPrecoverage
        (T₀.obj (hb.pullback g)) := by
    refine (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ?_, fun i ↦
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) ((hp i).map T₀).flip (hj i)⟩
    obtain ⟨i, y, hy⟩ := hjV (T₀.map f x)
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback ((hp i).map T₀) x y hy.symm
    exact ⟨i, z, hz⟩
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := P) hmem ?_
  rintro _ _ ⟨i⟩
  have hs : IsPullback (yoneda.map (pullback.snd f (j i)))
      (yoneda.map (pullback.fst f (j i) ≫ hb.snd g)) (yoneda.map (j i) ≫ b) g := by
    rw [Functor.map_comp]
    exact ((hp i).flip.map yoneda).paste_vert hf
  exact (T₀.map_comp _ _).symm ▸ (h i).property g _ _ hs

/-! ### Gluing along an open cover -/

section OpenCover

variable {I : Type u} {Q : Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {Q' : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- An open immersion of schemes is étale, relative to presheaves. -/
private theorem presheaf_etale_of_isOpenImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ G}
    (hf : (MorphismProperty.inverseImage @IsOpenImmersion.{u}
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    (MorphismProperty.inverseImage @Etale.{u} (BigFppfOver.toScheme B S hS)).presheaf f :=
  MorphismProperty.relative_monotone (fun _ _ _ (_ : IsOpenImmersion _) ↦ inferInstanceAs (Etale _))
    _ hf

/-- Let `V` be a coproduct of schemes `W i` in the site with étale maps `a i` to subsheaves of an
algebraic space `Q`.  A morphism `b : V ⟶ Q` that restricts to the maps `a i` is étale. -/
private theorem presheaf_etale_of_cofan (hQ : IsAlgebraicSpace B S hS Q.obj) (q : ∀ i, Q' i ⟶ Q)
    (hq : ∀ i, (MorphismProperty.inverseImage @IsOpenImmersion.{u}
      (BigFppfOver.toScheme B S hS)).presheaf (q i).hom)
    {W : I → BigFppfOver B S hS} {a : ∀ i, yoneda.obj (W i) ⟶ (Q' i).obj}
    (ha : ∀ i, (MorphismProperty.inverseImage @Etale.{u} (BigFppfOver.toScheme B S hS)).presheaf
      (a i))
    {V : BigFppfOver B S hS} (j : ∀ i, W i ⟶ V)
    (hj : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i)))
    (hjV : ∀ x : (BigFppfOver.toScheme B S hS).obj V,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (j i)))
    {b : yoneda.obj V ⟶ Q.obj} (hb : ∀ i, yoneda.map (j i) ≫ b = a i ≫ (q i).hom) :
    (MorphismProperty.inverseImage @Etale.{u} (BigFppfOver.toScheme B S hS)).presheaf b := by
  have : (MorphismProperty.inverseImage @Etale.{u} (BigFppfOver.toScheme B S
    hS)).IsStableUnderComposition :=
    Space.inverseImage_isStableUnderComposition B S hS etale_isStableUnderComposition
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  refine presheaf_of_forall_yoneda_map_comp _ (.of_diag hQ.diagonal_representable b) j hj hjV fun
    i ↦ ?_
  rw [hb]
  exact MorphismProperty.comp_mem _ _ _ (ha i) (presheaf_etale_of_isOpenImmersion (hq i))

/-- The sheaves of sets on a site with sheafification have coproducts. -/
private theorem hasColimitsOfShape_discrete_sheaf {C : Type v} [Category.{w} C]
    (J : GrothendieckTopology C) [HasSheafify J (Type u)] (I : Type u) :
    HasColimitsOfShape (Discrete I) (Sheaf J (Type u)) :=
  Sheaf.instHasColimitsOfShape

/-- Let `κ` be an infinite cardinal below the bound of the site, `Q` a sheaf and `q i : Q' i ⟶ Q` at
most `κ` open immersions such that every section of `Q` comes locally from the `Q' i`.  If each
`Q' i` is an algebraic space with an étale atlas of size at most `κ`, so is `Q`.  This is
[Stacks, Tag 02WR] with a bound on the atlas. -/
theorem HasAtlasOfSizeLE.of_openCover
    (q : ∀ i, Q' i ⟶ Q)
    (hq : ∀ i, (MorphismProperty.inverseImage @IsOpenImmersion.{u}
      (BigFppfOver.toScheme B S hS)).presheaf (q i).hom)
    (hloc : ∀ (T : (BigFppfOver B S hS)ᵒᵖ) (x : Q.obj.obj T),
      (⨆ i, Subfunctor.range (q i).hom).sieveOfSection x ∈ BigFppfOver.topology B S hS T.unop)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκ' : κ < B.cutoff) (hI : #I ≤ κ)
    (h : ∀ i, HasAtlasOfSizeLE (Q' i).obj κ) : HasAtlasOfSizeLE Q.obj κ := by
  have := hasColimitsOfShape_discrete_sheaf (BigFppfOver.topology B S hS) I
  choose hQ' W a ha ha' hW using h
  obtain ⟨V, j, ⟨hV⟩, hj, hjV, hVκ⟩ := exists_isColimit_cofan_of_size_le W hκ hκ' hI hW
  let g : ∐ Q' ⟶ Q := Sigma.desc q
  have hg (i : I) : (Sigma.ι Q' i).hom ≫ g.hom = (q i).hom :=
    congrArg (fun f : Q' i ⟶ Q ↦ f.hom) (Sigma.ι_comp_desc q i)
  have hc := coproductIsCoproduct Q'
  have hgs : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) g.hom := by
    refine ⟨fun {T} x ↦ GrothendieckTopology.superset_covering _ (fun V' f hf ↦ ?_) (hloc (op T) x)⟩
    obtain ⟨i, y, hy⟩ : ∃ i, Q.obj.map f.op x ∈ (Subfunctor.range (q i).hom).obj (op V') := by
      simpa [Subfunctor.sieveOfSection] using hf
    exact ⟨(Sigma.ι Q' i).hom.app _ y, (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hg i) (op V')) y).trans hy⟩
  have hQ : IsAlgebraicSpace B S hS Q.obj :=
    isAlgebraicSpace_of_open_cover B S hS Q.obj Q.property I Q' hQ' _ _ hc g.hom
      (fun i ↦ (hg i).symm ▸ hq i) hgs
      (isAlgebraicSpace_coproduct B S hS (fun i ↦ (Q' i).obj) hQ' _ _ hc W a ha ha' V j hV)
  obtain ⟨v, hv⟩ := exists_hom_yoneda_of_isColimit_cofan (Sigma.ι Q') a hV
  have hd (i : I) := (hQ' i).diagonal_representable
  have hvs := presheaf_inverseImage_of_isColimit_cofan _ hc hd hV hv inferInstance ha
  have hve := presheaf_inverseImage_of_isColimit_cofan _ hc hd hV hv
    (HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale) (Q := RingHom.Etale)) ha'
  have := isLocallySurjective_of_surjective_etale B S hS _ hvs hve
  refine ⟨hQ, V, v ≫ g.hom, presheaf_surjective_of_isLocallySurjective
    (.of_diag hQ.diagonal_representable _) (Presheaf.isLocallySurjective_comp _ _ _),
    presheaf_etale_of_cofan hQ q hq ha' j hj hjV fun i ↦ ?_, hVκ⟩
  rw [← Category.assoc, hv, Category.assoc, hg]

end OpenCover

end AlgebraicGeometry

/-! ### Quotient sheaves of restrictions -/

namespace DCAG.Groupoids

open AlgebraicGeometry

variable {C : Type v} [Category.{w} C] (J : GrothendieckTopology C) [HasSheafify J (Type u)]
  {S : Scheme.{u}} (F : C ⥤ Over S) [F.Full] {R : Over S} {U : C} (j : PreRelation R (F.obj U))

omit [F.Full] in
/-- Let `j` be a pre-relation on `U` and `g i : U' i ⟶ U` morphisms through one of which every point
of `U` factors locally.  A section of the quotient sheaf of `j` comes locally from the quotient
sheaves of the restrictions of `j` along the `g i`. -/
theorem sieveOfSection_iSup_range_mem {U : Over S} (j : PreRelation R U) {I : Type*}
    {U' : I → Over S} (g : ∀ i, U' i ⟶ U)
    (hg : ∀ (T : C) (y : F.obj T ⟶ U), (⨆ i, Subfunctor.range (F.op.whiskerLeft
      (yoneda.map (g i)))).sieveOfSection (U := op T) y ∈ J T)
    (T : Cᵒᵖ) (x : (quotientSheaf J F j).obj.obj T) :
    (⨆ i, Subfunctor.range (restrictQuotientSheafMap J F j (g i)).hom).sieveOfSection x ∈
      J T.unop := by
  have := isLocallySurjective_toQuotientSheaf J F j
  refine J.transitive (Presheaf.imageSieve_mem J (toQuotientSheaf J F j) x) _ ?_
  rintro T' f ⟨y, hy⟩
  refine J.superset_covering ?_ (hg T' y)
  intro T'' k hk
  change F.map k ≫ y ∈ (⨆ i, Subfunctor.range (F.op.whiskerLeft (yoneda.map (g i)))).obj _ at hk
  rw [Subfunctor.iSup_obj] at hk
  obtain ⟨i, l, hl : l ≫ g i = F.map k ≫ y⟩ := Set.mem_iUnion.1 hk
  let j' := PreRelation.restrict j (g i)
  have h : toQuotientSheaf J F j' ≫ (restrictQuotientSheafMap J F j (g i)).hom =
      F.op.whiskerLeft (yoneda.map (g i)) ≫ toQuotientSheaf J F j :=
    toQuotientSheaf_comp_quotientSheafMap J F j' j _ _ _ _
  have hx : (toQuotientSheaf J F j).app (op T'') (F.map k ≫ y) =
      (quotientSheaf J F j).obj.map (k ≫ f).op x := by
    rw [op_comp, Functor.map_comp]
    exact (NatTrans.naturality_apply (toQuotientSheaf J F j) k.op y).trans
      (congrArg ((quotientSheaf J F j).obj.map k.op) hy)
  change (quotientSheaf J F j).obj.map (k ≫ f).op x ∈
    (⨆ i, Subfunctor.range (restrictQuotientSheafMap J F j (g i)).hom).obj (op T'')
  rw [Subfunctor.iSup_obj]
  exact Set.mem_iUnion.2 ⟨i, (toQuotientSheaf J F j').app (op T'') l,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op T'')) l).trans
      ((congrArg ((toQuotientSheaf J F j).app (op T'')) hl).trans hx)⟩

omit [HasSheafify J (Type u)] in
/-- A covering `g : U' ⟶ U` of the site induces a locally surjective map of the functors of
points. -/
theorem isLocallySurjective_whiskerLeft_yoneda_map {U' : C} (g : U' ⟶ U)
    (hg : Sieve.generate (Presieve.singleton g) ∈ J U) :
    Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map (F.map g))) := by
  refine ⟨fun {T} x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := F.map_surjective x
  refine J.superset_covering ?_ (J.pullback_stable x hg)
  rintro T' k ⟨V, l, m, ⟨⟩, h⟩
  exact ⟨F.map l, (F.map_comp l g).symm.trans ((congrArg F.map h).trans (F.map_comp k x))⟩

omit [F.Full] in
/-- Let the pre-relation `j'` be the restriction of the pre-equivalence relation `j` along `q`.  If
`q` is locally surjective on functors of points, the quotient sheaves of `j'` and `j` are
isomorphic. -/
theorem nonempty_quotientSheaf_iso_of_isPullback {R' U U' : Over S} {j : PreRelation R U}
    {j' : PreRelation R' U'} {q : U' ⟶ U} {r : R' ⟶ R} (h : IsPullback r j' j (prod.map q q))
    (hj : IsPreEquivalenceRelation j)
    (hq : Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map q))) :
    Nonempty (quotientSheaf J F j' ≅ quotientSheaf J F j) := by
  let e := h.flip.isoPullback
  have he : e.hom ≫ PreRelation.restrict j q = j' := h.flip.isoPullback_hom_fst
  have he' : e.inv ≫ j' = PreRelation.restrict j q := h.flip.isoPullback_inv_fst
  have := restrictQuotientSheafMap_isIso J F j q hj hq
  have h₁ (p : U' ⨯ U' ⟶ U') : e.hom ≫ PreRelation.restrict j q ≫ p = (j' ≫ p) ≫ 𝟙 U' := by
    rw [← he, Category.comp_id, Category.assoc]
  have h₂ (p : U' ⨯ U' ⟶ U') : e.inv ≫ j' ≫ p = (PreRelation.restrict j q ≫ p) ≫ 𝟙 U' := by
    rw [← he', Category.comp_id, Category.assoc]
  exact ⟨quotientSheafMapIso J F j' _ e.hom (𝟙 _) e.inv (𝟙 _) (h₁ _) (h₁ _) (h₂ _) (h₂ _)
    (Category.comp_id _) (Category.comp_id _) ≪≫ asIso (restrictQuotientSheafMap J F j q)⟩

end DCAG.Groupoids

end
