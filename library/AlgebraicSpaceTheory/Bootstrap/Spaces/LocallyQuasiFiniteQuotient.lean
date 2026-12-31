/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FlatRelationQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.FiniteFlatQuotient.SubgroupoidDivision
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.OpenIdentity
public import AlgebraicSpaceTheory.Bootstrap.Spaces.AtlasGluing
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasiSplittingAffineLocalization
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.RefinementSiteData
public import SchemeTheory.Descent.LocalOnSourceTopologies.Fppf
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.RestrictionAffineQuotient
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionQuotientImmersion

/-!
# Quotients by locally quasi-finite relations

The fppf quotient sheaf of a flat, locally finitely presented and locally quasi-finite equivalence
relation of schemes is an algebraic space.

## Main results

* `AlgebraicGeometry.hasAtlasOfSizeLE_quotientSheaf_of_isAffine`: the case of a relation on an
  affine scheme `U`, with an étale atlas of size at most that of `U`.
* `AlgebraicGeometry.isAlgebraicSpace_quotientSheaf_of_locallyQuasiFinite`: the general case.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04S6
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal DCAG.Groupoids DCAG.Morphisms

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)

/-! ### Schemes over the base in the site -/

/-- A scheme over `S` in the site, as an object of the site over `S`. -/
private abbrev siteObj {U : Over S} (hU : B.Contains U.left) : BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk U.hom : B.obj hU ⟶ B.obj hS)

/-- A morphism over `S` of schemes in the site, as a morphism of the site over `S`. -/
private abbrev siteHom {U V : Over S} (hU : B.Contains U.left) (hV : B.Contains V.left)
    (f : U ⟶ V) :
    siteObj hS hU ⟶ siteObj hS hV :=
  Over.homMk (ObjectProperty.homMk f.left) (ObjectProperty.hom_ext _ (Over.w f))

/-- The size of an affine scheme bounds that of an affine scheme that it covers by a flat map. -/
private theorem size_le_of_flat_of_surjective_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] [Flat f] [Surjective f] : Y.size ≤ X.size := by
  rw [Scheme.size_of_isAffine X, Scheme.size_of_isAffine Y]
  exact max_le_max_left _ (mk_le_of_injective (f.app_injective_of_flat_of_surjective ⊤))

variable (G : GroupoidScheme S)

/-- The fppf quotient sheaf of a groupoid scheme on the site. -/
private noncomputable abbrev quotient : Sheaf (BigFppfOver.topology B S hS) (Type u) :=
  quotientSheaf (BigFppfOver.topology B S hS) (Over.post (X := B.obj hS) B.inclusion)
    (groupoidPreRelation G)

/-! ### Relations with open identity and their restrictions -/

section OpenIdentity

variable {hS G} (hU : B.Contains G.objects.left) [Mono (groupoidPreRelation G)]
include hU

/-- If the identity of a flat, locally finitely presented equivalence relation on `U` is an open
immersion, its quotient is an algebraic space with an étale atlas of size at most that of `U`. -/
private theorem hasAtlasOfSizeLE_of_isOpenImmersion_identity [IsOpenImmersion G.identity.left]
    [Flat G.source.left] [LocallyOfFinitePresentation G.source.left] :
    HasAtlasOfSizeLE (quotient hS G).obj G.objects.left.size := by
  have := isEquivalenceRelation_of_mono_groupoidPreRelation G
  have hR := B.contains_arrows_of_isEquivalenceRelation G hU
  have := G.etale_source_of_isOpenImmersion_identity
  have := G.etale_target_of_isOpenImmersion_identity
  let s := siteHom hS hR hU G.source
  let t := siteHom hS hR hU G.target
  have : IsEtaleEquivalenceRelation (Space.relation B S hS s t) :=
    { isEquivalenceRelation := groupoidPreRelation_isEquivalenceRelation G
      etale_source := (GroupoidScheme.groupoidPreRelation_source G).symm ▸ inferInstance
      etale_target := (GroupoidScheme.groupoidPreRelation_target G).symm ▸ inferInstance }
  exact ⟨Space.isAlgebraicSpace_quotient B S hS s t, _, Space.quotientMap B S hS s t,
    Space.quotientMap_surjective B S hS s t, Space.quotientMap_etale B S hS s t, le_rfl⟩

/-- Let the flat, locally finitely presented relation `G` on an affine scheme `U` be
the restriction of a groupoid scheme `K` along a finite, faithfully flat, locally finitely presented
morphism `q : U ⟶ Ū`.  If the kernel pair of `q` is open in the arrows of `G`, then the quotient of
`G` has an étale atlas of size at most that of `U`. -/
private theorem hasAtlasOfSizeLE_of_isPullback [IsAffine G.objects.left]
    [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]
    {K : GroupoidScheme S} [IsAffine K.objects.left] {q : G.objects ⟶ K.objects}
    {r : G.arrows ⟶ K.arrows} (hq : IsFiniteLocallyFree q.left) [Surjective q.left]
    (h : IsPullback r (groupoidPreRelation G) (groupoidPreRelation K) (prod.map q q))
    {R : Over S} (k : R ⟶ G.arrows) (hk : IsPullback (k ≫ G.target) (k ≫ G.source) q q)
    [IsOpenImmersion k.left] : HasAtlasOfSizeLE (quotient hS G).obj G.objects.left.size := by
  obtain ⟨_, _, _⟩ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).1 hq
  have := GroupoidScheme.mono_groupoidPreRelation_of_isPullback h
  have := GroupoidScheme.isOpenImmersion_identity_of_isPullback h k hk
  have : MorphismProperty.IsLocalAtSource (@Flat.{u}) Scheme.fppfPrecoverage :=
    .of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  have : Flat K.source.left :=
    GroupoidScheme.source_mem_of_isPullback @Flat h (inferInstanceAs (Flat (_ ≫ _)))
  have : LocallyOfFinitePresentation K.source.left :=
    GroupoidScheme.source_mem_of_isPullback @LocallyOfFinitePresentation h
      (inferInstanceAs (LocallyOfFinitePresentation (_ ≫ _)))
  have hK : K.objects.left.size ≤ G.objects.left.size :=
    size_le_of_flat_of_surjective_of_isAffine q.left
  have hKU := hK.trans_lt hU
  obtain ⟨e⟩ := nonempty_quotientSheaf_iso_of_isPullback (BigFppfOver.topology B S hS)
    (Over.post (X := B.obj hS) B.inclusion) h (groupoidPreRelation_isPreEquivalenceRelation K)
    (isLocallySurjective_whiskerLeft_yoneda_map _ _ (siteHom hS hU hKU q)
      (Space.singleton_mem_bigFppfOver_topology_of_flat B S hS _ ‹_› ‹_› ‹_›))
  exact ((hasAtlasOfSizeLE_of_isOpenImmersion_identity hKU).of_iso
    ((sheafToPresheaf _ _).mapIso e)).mono hK

end OpenIdentity

/-! ### The quotient near a point -/

/-- A property that is stable under base change and composition passes from the source of a groupoid
scheme `G` and a morphism `g` to the source and the target of the restriction of `G` along `g`. -/
theorem restriction_source_target_mem {G : GroupoidScheme S} (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {U : Over S} (g : U ⟶ G.objects)
    (hs : P G.source.left) (hg : P g.left) (R : GroupoidScheme.Restriction G g) :
    P R.groupoid.source.left ∧ P R.groupoid.target.left := by
  have h : P (pullback.snd g G.target ≫ G.source).left := P.comp_mem _ _
    (P.of_isPullback ((IsPullback.of_hasPullback g G.target).map (Over.forget S)) hg) hs
  exact ⟨restriction_source_mem G g R P h, restriction_target_mem G g R P h⟩

section Affine

variable {G : GroupoidScheme S} [IsAffine G.objects.left]

/-- The projections of the product of an affine scheme over `S` with itself are separated. -/
private theorem isSeparated_prod_fst_left (U : Over S) [IsAffine U.left] :
    IsSeparated (prod.fst : U ⨯ U ⟶ U).left ∧ IsSeparated (prod.snd : U ⨯ U ⟶ U).left := by
  rw [← Over.prodLeftIsoPullback_hom_fst, ← Over.prodLeftIsoPullback_hom_snd]
  exact ⟨inferInstance, inferInstance⟩

/-- The source and the target of an equivalence relation on an affine scheme are separated. -/
private theorem isSeparated_source_target [Mono (groupoidPreRelation G)] :
    IsSeparated G.source.left ∧ IsSeparated G.target.left := by
  obtain ⟨_, _⟩ := isSeparated_prod_fst_left G.objects
  rw [← GroupoidScheme.groupoidPreRelation_source, ← GroupoidScheme.groupoidPreRelation_target,
    Over.comp_left, Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

variable [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]
  [Flat G.target.left] [LocallyOfFinitePresentation G.target.left]

omit [IsAffine G.objects.left] in
/-- If the source and the target of a groupoid scheme are flat and locally of finite presentation,
those of an open finite subgroupoid are finite locally free. -/
private theorem isFiniteLocallyFree_subgroupoid (P : GroupoidScheme.OpenFiniteSubgroupoid G) :
    IsFiniteLocallyFree P.subgroupoid.source.left ∧
      IsFiniteLocallyFree P.subgroupoid.target.left := by
  have := P.arrows_open
  have : IsIso P.inclusion.mapObjects := P.mapObjects_eq ▸ inferInstance
  have : IsIso P.inclusion.mapObjects.left := (Over.forget _).map_isIso _
  have hs : P.subgroupoid.source.left =
      P.inclusion.mapArrows.left ≫ G.source.left ≫ inv P.inclusion.mapObjects.left := by
    rw [← Category.assoc, P.inclusion.map_source_left, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have ht : P.subgroupoid.target.left =
      P.inclusion.mapArrows.left ≫ G.target.left ≫ inv P.inclusion.mapObjects.left := by
    rw [← Category.assoc, P.inclusion.map_target_left, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
  exact ⟨⟨P.source_finite, hs ▸ inferInstance, hs ▸ inferInstance⟩,
    ⟨P.target_finite, ht ▸ inferInstance, ht ▸ inferInstance⟩⟩

variable [Mono (groupoidPreRelation G)]

omit [IsAffine G.objects.left] [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]
  [Flat G.target.left] [LocallyOfFinitePresentation G.target.left] in
/-- An open subgroupoid of an equivalence relation is an equivalence relation. -/
private theorem mono_groupoidPreRelation_subgroupoid (P : GroupoidScheme.OpenFiniteSubgroupoid G) :
    Mono (groupoidPreRelation P.subgroupoid) := by
  have := P.arrows_open
  have : Mono P.inclusion.mapArrows := Over.mono_of_mono_left _
  have h : groupoidPreRelation P.subgroupoid ≫
      prod.map P.inclusion.mapObjects P.inclusion.mapObjects =
        P.inclusion.mapArrows ≫ groupoidPreRelation G := by
    rw [prod.lift_map, prod.comp_lift, P.inclusion.map_target, P.inclusion.map_source]
  have : Mono (P.inclusion.mapArrows ≫ groupoidPreRelation G) := mono_comp _ _
  exact mono_of_mono_fac h

variable [LocallyQuasiFinite G.source.left]

omit [IsAffine G.objects.left] [Flat G.source.left] [Flat G.target.left]
  [LocallyOfFinitePresentation G.target.left] [Mono (groupoidPreRelation G)] in
/-- If the source of a groupoid scheme `R` on `U` is locally of finite presentation and locally
quasi-finite, then `R ⟶ U ×_S U` is locally of finite type and locally quasi-finite. -/
private theorem locallyQuasiFinite_groupoidPreRelation_left :
    LocallyOfFiniteType (groupoidPreRelation G).left ∧
      LocallyQuasiFinite (groupoidPreRelation G).left := by
  let p := (prod.snd : G.objects ⨯ G.objects ⟶ _).left
  have hs : (groupoidPreRelation G).left ≫ p = G.source.left :=
    congrArg Over.Hom.left (GroupoidScheme.groupoidPreRelation_source G)
  have : LocallyOfFiniteType ((groupoidPreRelation G).left ≫ p) := hs ▸ inferInstance
  have : LocallyQuasiFinite ((groupoidPreRelation G).left ≫ p) := hs ▸ inferInstance
  have := locallyOfFiniteType_of_comp (groupoidPreRelation G).left p
  exact ⟨this, LocallyQuasiFinite.of_comp (groupoidPreRelation G).left p⟩

/-- If a flat, locally finitely presented and locally
quasi-finite equivalence relation on an affine scheme `U` has an open finite subgroupoid, its
quotient has an étale atlas of size at most that of `U`. -/
private theorem hasAtlasOfSizeLE_of_openFiniteSubgroupoid (hU : B.Contains G.objects.left)
    (P : GroupoidScheme.OpenFiniteSubgroupoid G) :
    HasAtlasOfSizeLE (quotient hS G).obj G.objects.left.size := by
  have := P.arrows_open
  have : IsIso P.inclusion.mapObjects := P.mapObjects_eq ▸ inferInstance
  obtain ⟨_, _⟩ := isFiniteLocallyFree_subgroupoid P
  have := mono_groupoidPreRelation_subgroupoid P
  obtain ⟨_, _⟩ := locallyQuasiFinite_groupoidPreRelation_left (G := G)
  obtain ⟨Q, hQ, K, he, F, hF, h, -⟩ :=
    exists_finiteFlatQuotient_isAffine_of_mono_groupoidPreRelation G P.subgroupoid P.inclusion
  have : IsAffine K.objects.left := he ▸ hQ
  let e := (asIso P.inclusion.mapObjects).symm
  have hF' : F.mapObjects = e.hom ≫ Q.quotientMap ≫ (eqToIso he.symm).hom :=
    hF.trans (Category.assoc _ _ _)
  have hk : IsPullback (P.inclusion.mapArrows ≫ G.target) (P.inclusion.mapArrows ≫ G.source)
      F.mapObjects F.mapObjects := by
    refine Q.kernelPair.of_iso (Iso.refl _) e.symm e.symm (eqToIso he.symm) ?_ ?_ ?_ ?_
    · simpa [e] using P.inclusion.map_target.symm
    · simpa [e] using P.inclusion.map_source.symm
    all_goals simp [hF', e]
  obtain ⟨_, _, _⟩ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).1
    Q.finiteLocallyFree
  have := Q.surjective
  have hl : F.mapObjects.left = e.hom.left ≫ Q.quotientMap.left ≫ (eqToIso he.symm).hom.left :=
    congrArg Over.Hom.left hF'
  have hq : IsFiniteLocallyFree F.mapObjects.left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      (hl ▸ ⟨inferInstance, inferInstance, inferInstance⟩)
  have : Surjective F.mapObjects.left := hl ▸ inferInstance
  exact hasAtlasOfSizeLE_of_isPullback hU hq h P.inclusion.mapArrows hk

/-- Let `u` be a point of an affine scheme `U`, and `G` a flat, locally finitely presented and
locally quasi-finite equivalence relation on `U`.  There is an étale morphism `U' ⟶ U`
from an affine scheme whose image contains `u` such that the quotient of the restriction of `G` to
`U'` has an étale atlas of size at most that of `U'`. -/
private theorem exists_etale_hasAtlasOfSizeLE (hU : B.Contains G.objects.left)
    (u : G.objects.left) :
    ∃ (U' : Over S) (g : U' ⟶ G.objects), IsAffine U'.left ∧ Etale g.left ∧ u ∈ Set.range g.left ∧
      HasAtlasOfSizeLE (quotient hS (GroupoidScheme.restrict G g).groupoid).obj U'.left.size := by
  have := isEquivalenceRelation_of_mono_groupoidPreRelation G
  obtain ⟨_, _⟩ := isSeparated_source_target (G := G)
  have hR := B.contains_arrows_of_isEquivalenceRelation G hU
  let D : Space.QuasiSplittingSituation.{u} :=
    { S := S
      groupoid := G
      u := u
      sourceQuasiFiniteAtIdentity :=
        (forall_quasiFiniteAt_iff _).2 ⟨inferInstance, inferInstance⟩ _ }
  have hP : B.Contains (pullback G.source G.target).left :=
    (Scheme.size_congr (PreservesPullback.iso (Over.forget S) G.source G.target)).trans_lt
      (Scheme.size_pullback_lt _ _ hR hR)
  have hK : B.Contains (Spec (G.objects.left.residueField u)) :=
    (Scheme.size_le_of_mono_quasiCompact (G.objects.left.fromSpecResidueField u)).trans_lt hU
  obtain ⟨_, _, R', U', j, u', -, -, _, -, _, hu, -, -, hs⟩ :=
    GroupoidScheme.exists_isAffine_isQuasiSplitAt_of_quasiSplittingSituation D B hS hU hR hP hK
  let g : U' ⟶ G.objects := j ≫ R'.hom.mapObjects
  let H := GroupoidScheme.restrict G g
  obtain ⟨P⟩ := hs H
  have hH : H.groupoid.objects.left.size = U'.left.size := by rw [H.objects_eq]
  have : IsAffine H.groupoid.objects.left := by
    rwa [H.objects_eq]
  have hU' : U'.left.size ≤ G.objects.left.size := Scheme.size_le_of_locallyOfFiniteType g.left
  have := mono_groupoidPreRelation_restriction G g H
  obtain ⟨_, _⟩ := restriction_source_target_mem @Flat g ‹_› inferInstance H
  obtain ⟨_, _⟩ := restriction_source_target_mem @LocallyOfFinitePresentation g ‹_› inferInstance H
  obtain ⟨_, _⟩ := restriction_source_target_mem @LocallyQuasiFinite g ‹_› inferInstance H
  exact ⟨U', g, ‹_›, ‹_›, ⟨u', hu⟩, hH ▸ hasAtlasOfSizeLE_of_openFiniteSubgroupoid hS
    ((hH.trans_le hU').trans_lt hU) P.toOpenFiniteSubgroupoid⟩

end Affine

/-! ### Gluing along a covering -/

section Covering

variable {G : GroupoidScheme S} [Mono (groupoidPreRelation G)]
  [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]
  [Flat G.target.left] [LocallyOfFinitePresentation G.target.left]

/-- Every point of `U` with values in a scheme of the site factors locally through one of the
members of a covering `g i : U' i ⟶ U` by flat, locally finitely presented morphisms. -/
private theorem sieveOfSection_iSup_range_yoneda_mem {U : Over S} (hU : B.Contains U.left)
    {I : Type u} {U' : I → Over S} (g : ∀ i, U' i ⟶ U) (hg : ∀ i, Flat (g i).left)
    (hg' : ∀ i, LocallyOfFinitePresentation (g i).left)
    (hgU : ∀ u : U.left, ∃ i, u ∈ Set.range (g i).left) (hU' : ∀ i, B.Contains (U' i).left)
    (T : BigFppfOver B S hS) (y : (Over.post (X := B.obj hS) B.inclusion).obj T ⟶ U) :
    (⨆ i, Subfunctor.range ((Over.post (X := B.obj hS) B.inclusion).op.whiskerLeft
      (yoneda.map (g i)))).sieveOfSection (U := op T) y ∈ BigFppfOver.topology B S hS T := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have hcov : Sieve.ofArrows _ (fun i ↦ siteHom hS (hU' i) hU (g i)) ∈
      BigFppfOver.topology B S hS (siteObj hS hU) :=
    BigFppfOver.sieve_generate_ofArrows_mem_topology _ _
      ((Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun u ↦ hgU u, fun i ↦ ⟨hg i, hg' i⟩⟩)
  obtain ⟨y', rfl⟩ : ∃ y' : T ⟶ siteObj hS hU, F.map y' = y :=
    (Over.post (X := B.obj hS) B.inclusion).map_surjective (Y := siteObj hS hU) y
  refine GrothendieckTopology.superset_covering _ ?_
    (GrothendieckTopology.pullback_stable _ y' hcov)
  rintro T' k ⟨V, l, m, ⟨i⟩, h⟩
  change F.map k ≫ F.map y' ∈ (⨆ i, Subfunctor.range (F.op.whiskerLeft (yoneda.map (g i)))).obj _
  rw [Subfunctor.iSup_obj]
  exact Set.mem_iUnion.2 ⟨i, F.map l, (F.map_comp l _).symm.trans
    ((congrArg F.map h).trans (F.map_comp k y'))⟩

/-- Let `G` be a flat, locally finitely presented equivalence relation on `U` and `g i : U' i ⟶ U` a
covering by flat, locally finitely presented morphisms, where neither the index set nor the `U' i`
are larger than `U`.  If the quotients of the restrictions of `G` to the `U' i` have étale atlases
of size at most that of `U' i`, the quotient of `G` has an étale atlas of size at most that of
`U`. -/
private theorem hasAtlasOfSizeLE_of_covering (hU : B.Contains G.objects.left) {I : Type u}
    {U' : I → Over S} (g : ∀ i, U' i ⟶ G.objects) (hg : ∀ i, Flat (g i).left)
    (hg' : ∀ i, LocallyOfFinitePresentation (g i).left)
    (hgU : ∀ u : G.objects.left, ∃ i, u ∈ Set.range (g i).left) (hI : #I ≤ G.objects.left.size)
    (hU' : ∀ i, (U' i).left.size ≤ G.objects.left.size)
    (h : ∀ i, HasAtlasOfSizeLE (quotient hS (GroupoidScheme.restrict G (g i)).groupoid).obj
      (U' i).left.size) : HasAtlasOfSizeLE (quotient hS G).obj G.objects.left.size := by
  let J := BigFppfOver.topology B S hS
  let F : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have := isEquivalenceRelation_of_mono_groupoidPreRelation G
  have := groupoidPreRelation_isEquivalenceRelation G
  have hs := GroupoidScheme.groupoidPreRelation_source G
  have ht := GroupoidScheme.groupoidPreRelation_target G
  have hq (i : I) : (MorphismProperty.inverseImage @IsOpenImmersion.{u}
      (BigFppfOver.toScheme B S hS)).presheaf
      (restrictQuotientSheafMap J F (groupoidPreRelation G) (g i)).hom :=
    Space.isOpenImmersion_restrictedQuotientMap B hS (groupoidPreRelation G) (g i)
      (hs.symm ▸ groupoidSource_surjective G) (ht.symm ▸ groupoidTarget_surjective G)
      (hs.symm ▸ inferInstance) (ht.symm ▸ inferInstance) (hs.symm ▸ inferInstance)
      (ht.symm ▸ inferInstance) (hg i) (hg' i)
  have hq' (i : I) : HasAtlasOfSizeLE (quotientSheaf J F
      (PreRelation.restrict (groupoidPreRelation G) (g i))).obj G.objects.left.size :=
    ((h i).mono (hU' i)).of_iso
      ((sheafToPresheaf _ _).mapIso (groupoidRestrictionQuotientIso J F G (g i) _)).symm
  exact .of_openCover (fun i ↦ restrictQuotientSheafMap J F (groupoidPreRelation G) (g i)) hq
    (sieveOfSection_iSup_range_mem J F (groupoidPreRelation G) g
      (sieveOfSection_iSup_range_yoneda_mem hS hU g hg hg' hgU fun i ↦ (hU' i).trans_lt hU))
    (Scheme.aleph0_le_size _) hU hI hq'

variable [LocallyQuasiFinite G.source.left]

/-- The fppf quotient sheaf of a flat, locally finitely presented and locally quasi-finite
equivalence relation on an affine scheme `U` of the site is an algebraic space with an étale atlas
of size at most that of `U`.  This is a case of [Stacks, Tag 04S6]. -/
theorem hasAtlasOfSizeLE_quotientSheaf_of_isAffine [IsAffine G.objects.left]
    (hU : B.Contains G.objects.left) :
    HasAtlasOfSizeLE (quotientSheaf (BigFppfOver.topology B S hS)
      (Over.post (X := B.obj hS) B.inclusion) (groupoidPreRelation G)).obj G.objects.left.size := by
  choose U' g _ _ hgu h using exists_etale_hasAtlasOfSizeLE hS (G := G) hU
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun u ↦ Set.range (g u).left)
    (fun u ↦ (g u).left.isOpenMap.isOpen_range) fun u _ ↦ Set.mem_iUnion.2 ⟨u, hgu u⟩
  refine hasAtlasOfSizeLE_of_covering hS hU (I := t) (fun i ↦ g i) (fun i ↦ inferInstance)
    (fun i ↦ inferInstance) (fun u ↦ ?_) (mk_le_aleph0.trans (Scheme.aleph0_le_size _))
    (fun i ↦ Scheme.size_le_of_locallyOfFiniteType (g i).left) fun i ↦ h i
  obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ u))
  exact ⟨⟨i, hi⟩, hu⟩

/-- The fppf quotient sheaf of a flat, locally finitely presented and locally quasi-finite
equivalence relation on a scheme of the site is an algebraic space.  This is a case of
[Stacks, Tag 04S6]. -/
theorem isAlgebraicSpace_quotientSheaf_of_locallyQuasiFinite (hU : B.Contains G.objects.left) :
    IsAlgebraicSpace B S hS (quotientSheaf (BigFppfOver.topology B S hS)
      (Over.post (X := B.obj hS) B.inclusion) (groupoidPreRelation G)).obj := by
  have := isEquivalenceRelation_of_mono_groupoidPreRelation G
  let g (V : G.objects.left.affineOpens) : Over.mk (V.1.ι ≫ G.objects.hom) ⟶ G.objects :=
    Over.homMk V.1.ι
  have (V : G.objects.left.affineOpens) : IsOpenImmersion (g V).left :=
    inferInstanceAs (IsOpenImmersion V.1.ι)
  refine (hasAtlasOfSizeLE_of_covering hS hU g (fun V ↦ inferInstance) (fun V ↦ inferInstance)
    (fun u ↦ ?_) (Scheme.mk_affineOpens_le_size _) (fun V ↦ Scheme.size_coe_opens_le _ V.1)
    fun V ↦ ?_).1
  · obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((iSup_affineOpens_eq_top G.objects.left).ge (Set.mem_univ u))
    exact ⟨V, ⟨u, hV⟩, rfl⟩
  · let H := GroupoidScheme.restrict G (g V)
    have hH : H.groupoid.objects.left.size = (V.1 : Scheme).size := by rw [H.objects_eq]; rfl
    have : IsAffine H.groupoid.objects.left := by rw [H.objects_eq]; exact V.2
    have := mono_groupoidPreRelation_restriction G (g V) H
    obtain ⟨_, _⟩ := restriction_source_target_mem @Flat (g V) ‹_› inferInstance H
    obtain ⟨_, _⟩ := restriction_source_target_mem @LocallyOfFinitePresentation (g V) ‹_›
      inferInstance H
    obtain ⟨_, _⟩ := restriction_source_target_mem @LocallyQuasiFinite (g V) ‹_› inferInstance H
    exact (hasAtlasOfSizeLE_quotientSheaf_of_isAffine hS
      ((hH.trans_le (Scheme.size_coe_opens_le _ V.1)).trans_lt hU)).mono hH.le

end Covering

end AlgebraicGeometry

end
