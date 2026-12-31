/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteEtaleSchematicLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified.Examples.OverField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleFieldAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantAffineNeighborhood

/-!
# The schematic locus of an algebraic space with a finite étale cover

Let `U ⟶ F` be a finite étale surjective morphism from a quasi-separated scheme to an algebraic
space. Then every point of codimension zero of `F` lies in an open subspace that is a scheme (Stacks
0BAS).

A codimension-zero point has a finite fibre in `U`, which lies in an affine open that is invariant
under `U ×_F U`. The quotient of this affine open is an affine open subspace of `F` (Stacks 03BM).

## Main results

* `AlgebraicGeometry.Space.codimensionZero_mem_schematicLocus`

## References

* [Stacks Project, Tag 0BAS](https://stacks.math.columbia.edu/tag/0BAS)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 07TW](https://stacks.math.columbia.edu/tag/07TW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}

/-- Let `U ⟶ F` be a surjective étale morphism from an affine scheme to an algebraic space such that
`U ×_F U` is affine and finite locally free over `U` by both projections. Then `F` is a scheme
(Stacks 03BM). -/
theorem isRepresentable_of_isAffine_atlas_of_isFiniteLocallyFree_relation
    (hF : IsAlgebraicSpace B S hS F) {R : BigFppfOver B S hS} (q : yoneda.obj U ⟶ F)
    (t s : R ⟶ U) (hR : IsPullback (yoneda.map t) (yoneda.map s) q q)
    (hqsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hqetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hRaff : IsAffine ((BigFppfOver.toScheme B S hS).obj R))
    (hflfs : DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s))
    (hflft : DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t)) :
    F.IsRepresentable := by
  classical
  have : IsAffine ((Over.post B.inclusion).obj U).left := hUaff
  have : IsAffine ((Over.post B.inclusion).obj R).left := hRaff
  have : DCAG.Morphisms.IsFiniteLocallyFree ((Over.post B.inclusion).map s).left := hflfs
  have : DCAG.Morphisms.IsFiniteLocallyFree ((Over.post B.inclusion).map t).left := hflft
  have : IsEquivalenceRelation ((Over.post B.inclusion).map t)
      ((Over.post B.inclusion).map s) := isEquivalenceRelation_of_isPullback B S hS q t s hR
  obtain ⟨A, _, g, π, hsize, hflf, hsurjπ, hpb⟩ :=
    exists_quotient_of_isFiniteLocallyFree_relation S
      ((Over.post B.inclusion).map t) ((Over.post B.inclusion).map s)
  have hAcontains : B.Contains (Spec (CommRingCat.of A)) := lt_of_le_of_lt hsize U.left.2
  obtain ⟨m, e, -, -⟩ :=
    exists_iso_yoneda_of_isPullback B S hS hF q t s hR hqsurj hqetale
      (U' := Over.mk (⟨g⟩ : B.obj hAcontains ⟶ B.obj hS)) π
      (DCAG.Morphisms.IsFiniteLocallyFree.flat π.left)
      (DCAG.Morphisms.IsFiniteLocallyFree.locallyOfFinitePresentation π.left) hsurjπ hpb
  exact Functor.IsRepresentable.mk' e.symm

/-- Let `q : U ⟶ F` be a finite étale morphism from a scheme. Then a projection `U ×_F U ⟶ U` is
finite locally free. -/
private theorem isFiniteLocallyFree_map_of_isPullback
    {q : yoneda.obj U ⟶ F} {R : BigFppfOver B S hS} {t s : R ⟶ U}
    (hqfinite : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hqetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hR : IsPullback (yoneda.map t) (yoneda.map s) q q) :
    DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s) := by
  have : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map s) :=
    hqfinite.property q _ _ hR
  have : Etale ((BigFppfOver.toScheme B S hS).map s) := hqetale.property q _ _ hR
  exact (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- Let `q : U ⟶ F` be a finite étale surjective morphism from a scheme to an algebraic space, and
let `W` be an affine open of `U` that is invariant under `U ×_F U`. Then the image of `W` in `F` is
an open subspace (Stacks 07TW) and a scheme (Stacks 03BM). -/
theorem isOpenSubspace_and_isRepresentable_invariantSubspace
    (hF : IsAlgebraicSpace B S hS F) (q : yoneda.obj U ⟶ F)
    (hqsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hqetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hqfinite : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens) (hWaff : IsAffineOpen W)
    (hWinv : IsInvariantSubscheme B S hS hqsurj (Subobject.mk W.ι)) :
    IsOpenSubspace B S hS (invariantSubspace B S hS q (Subobject.mk W.ι)) ∧
      (invariantSubspace B S hS q (Subobject.mk W.ι)).toFunctor.IsRepresentable := by
  classical
  have hZopen := _root_.AlgebraicGeometry.isOpenImmersion_subobjectMk_opens_arrow W
  have hZimm : _root_.AlgebraicGeometry.IsImmersion (Subobject.mk W.ι).arrow := inferInstance
  obtain ⟨hGalg, hGι⟩ := isAlgebraicSpace_and_presheaf_invariantSubspace B S hS hqsurj hqetale
    (isEffectiveDescentAlongSurjectiveEtale_isOpenImmersion B S hS)
    hF (Subobject.mk W.ι) hZimm hZopen hWinv
  refine ⟨⟨hGalg, hGι⟩, ?_⟩
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS (Subobject.mk W.ι) hZimm
  obtain ⟨k, hksq⟩ :=
    exists_isPullback_yoneda_presentation B S hS hqsurj (Subobject.mk W.ι) hWinv i e hei
  have hk {P : MorphismProperty (BigFppfOver B S hS)} (hP : P.presheaf q) : P.presheaf k :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hksq.flip hP
  have hksurj := hk hqsurj
  have hA : IsPullback (yoneda.map (hksurj.rep.fst' k)) (yoneda.map (hksurj.rep.snd k)) k k :=
    hksurj.rep.isPullback' k
  have hWaff' : IsAffine (W : Scheme.{u}) := hWaff
  have hZaff : IsAffine ((Subobject.mk W.ι : Scheme.{u})) :=
    IsAffine.of_isIso (Subobject.underlyingIso W.ι).hom
  have hVaff : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := IsAffine.of_isIso e.hom
  have hAaff : IsAffine ((BigFppfOver.toScheme B S hS).obj (hksurj.rep.pullback k)) :=
    isAffine_of_isFinite ((BigFppfOver.toScheme B S hS).map (hksurj.rep.snd k))
      ((hk hqfinite).property k _ _ hA) hVaff
  exact isRepresentable_of_isAffine_atlas_of_isFiniteLocallyFree_relation B S hS hGalg k
    (hksurj.rep.fst' k) (hksurj.rep.snd k) hA hksurj (hk hqetale) hVaff hAaff
    (isFiniteLocallyFree_map_of_isPullback B S hS (hk hqfinite) (hk hqetale) hA)
    (isFiniteLocallyFree_map_of_isPullback B S hS (hk hqfinite) (hk hqetale) hA.flip)

/-- The projections `U ×_F U ⟶ U` of a finite morphism `q : U ⟶ F` are quasi-compact. -/
private theorem isQuasiCompact_fst_and_snd (q : yoneda.obj U ⟶ F)
    (hq : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q) :
    IsQuasiCompact B S hS (pullback.fst q q) ∧ IsQuasiCompact B S hS (pullback.snd q q) := by
  have hle : MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS) ≤ MorphismProperty.inverseImage
      (@QuasiCompact.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS) := by
    intro A A' f hf
    have : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map f) := hf
    change QuasiCompact ((BigFppfOver.toScheme B S hS).map f)
    infer_instance
  have hsq := IsPullback.of_hasPullback q q
  exact ⟨isQuasiCompact_of_presheaf_quasiCompact B S hS (MorphismProperty.relative_monotone hle _
      ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq.flip hq)),
    isQuasiCompact_of_presheaf_quasiCompact B S hS (MorphismProperty.relative_monotone hle _
      ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq hq))⟩

/-- An open `W` of `U` is invariant under `U ×_F U` if its preimages under the two projections have
the same points. -/
private theorem isInvariantSubscheme_mk_opens_ι {q : yoneda.obj U ⟶ F}
    (hq : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (hW : ∀ r : (BigFppfOver.toScheme B S hS).obj (atlasRelation B S hS hq),
      ((BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hq)).base r ∈ W ↔
        ((BigFppfOver.toScheme B S hS).map (atlasRelationTarget B S hS hq)).base r ∈ W) :
    IsInvariantSubscheme B S hS hq (Subobject.mk W.ι) := by
  have hopens : (BigFppfOver.toScheme B S hS).map (atlasRelationTarget B S hS hq) ⁻¹ᵁ W =
      (BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hq) ⁻¹ᵁ W := by
    ext r
    exact (hW r).symm
  change (Subobject.pullback ((BigFppfOver.toScheme B S hS).map
      (atlasRelationTarget B S hS hq))).obj (Subobject.mk W.ι) =
    (Subobject.pullback ((BigFppfOver.toScheme B S hS).map
      (atlasRelationSource B S hS hq))).obj (Subobject.mk W.ι)
  rw [subobjectPullback_mk_opens_ι, subobjectPullback_mk_opens_ι, hopens]

/-- Two points of `U` that correspond under `U ×_F U` have the same image in `F`. -/
private theorem pointsMap_target_eq {q : yoneda.obj U ⟶ F}
    (hq : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (a : points B S hS (yoneda.obj U))
    (r : (BigFppfOver.toScheme B S hS).obj (atlasRelation B S hS hq))
    (hr : ((BigFppfOver.toScheme B S hS).map (atlasRelationSource B S hS hq)).base r =
      pointsToScheme B S hS U a) :
    ∃ b : points B S hS (yoneda.obj U), pointsMap B S hS (yoneda.obj U) q b =
        pointsMap B S hS (yoneda.obj U) q a ∧ pointsToScheme B S hS U b =
      ((BigFppfOver.toScheme B S hS).map (atlasRelationTarget B S hS hq)).base r := by
  obtain ⟨c, hc⟩ := surjective_pointsToScheme B S hS (atlasRelation B S hS hq) r
  have hR : IsPullback (yoneda.map (atlasRelationTarget B S hS hq))
      (yoneda.map (atlasRelationSource B S hS hq)) q q := hq.rep.isPullback' q
  have hs : pointsMap B S hS (yoneda.obj (atlasRelation B S hS hq))
      (yoneda.map (atlasRelationSource B S hS hq)) c = a :=
    injective_pointsToScheme B S hS U (by rwa [pointsToScheme_pointsMap_yoneda, hc])
  exact ⟨pointsMap B S hS _ (yoneda.map (atlasRelationTarget B S hS hq)) c,
    by rw [pointsMap_eq_of_isPullback_relation B S hS q _ _ hR c, hs],
    by rw [pointsToScheme_pointsMap_yoneda, hc]⟩

/-- Let `q : U ⟶ F` be a finite étale surjective morphism from a quasi-separated scheme to an
algebraic space, and let `a` be a point of `U` over a point of codimension zero of `F`. Then `a`
lies in an affine open of `U` that is invariant under `U ×_F U`. -/
private theorem exists_isAffineOpen_isInvariantSubscheme_mem (hF : IsAlgebraicSpace B S hS F)
    {q : yoneda.obj U ⟶ F} (hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    (hqfinite : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hqetale : IsEtale B S hS q)
    (hqsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (a : points B S hS (yoneda.obj U))
    (ha : localRingDimension B S hS (pointsMap B S hS (yoneda.obj U) q a) = 0) :
    ∃ W : ((BigFppfOver.toScheme B S hS).obj U).Opens, IsAffineOpen W ∧
      pointsToScheme B S hS U a ∈ W ∧ IsInvariantSubscheme B S hS hqsurj (Subobject.mk W.ι) := by
  have hqetale' := presheaf_etale_of_isEtale B S hS hqetale
  have hR : IsPullback (yoneda.map (atlasRelationTarget B S hS hqsurj))
      (yoneda.map (atlasRelationSource B S hS hqsurj)) q q := hqsurj.rep.isPullback' q
  have : DCAG.Morphisms.IsFiniteLocallyFree ((Over.post B.inclusion).map
      (atlasRelationSource B S hS hqsurj)).left :=
    isFiniteLocallyFree_map_of_isPullback B S hS hqfinite hqetale' hR
  have : DCAG.Morphisms.IsFiniteLocallyFree ((Over.post B.inclusion).map
      (atlasRelationTarget B S hS hqsurj)).left :=
    isFiniteLocallyFree_map_of_isPullback B S hS hqfinite hqetale' hR.flip
  have : IsEquivalenceRelation ((Over.post B.inclusion).map (atlasRelationTarget B S hS hqsurj))
      ((Over.post B.inclusion).map (atlasRelationSource B S hS hqsurj)) :=
    isEquivalenceRelation_of_isPullback B S hS q _ _ hR
  obtain ⟨hfst, hsnd⟩ := isQuasiCompact_fst_and_snd B S hS q hqfinite
  obtain ⟨W₀, hW₀, hmem⟩ :=
    exists_isAffineOpen_fiber_subset B S hS hF U q hqetale hfst hsnd hUqs ha
  obtain ⟨W, hW, haW, hinv⟩ := exists_isAffineOpen_invariant_of_isFiniteLocallyFree
    ((Over.post B.inclusion).map (atlasRelationTarget B S hS hqsurj))
    ((Over.post B.inclusion).map (atlasRelationSource B S hS hqsurj))
    (pointsToScheme B S hS U a) W₀ hW₀ fun r hr ↦ by
      obtain ⟨b, hb, hbr⟩ := pointsMap_target_eq B S hS hqsurj a r hr
      exact hbr ▸ hmem b hb
  exact ⟨W, hW, haW, isInvariantSubscheme_mk_opens_ι B S hS hqsurj W hinv⟩

/-- Let `W` be an open of `U` that is invariant under `U ×_F U`. Then the points of `W` map to
points of its image in `F`. -/
private theorem pointsMap_mem_range_invariantSubspace {q : yoneda.obj U ⟶ F}
    (hq : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (hW : IsInvariantSubscheme B S hS hq (Subobject.mk W.ι))
    (a : points B S hS (yoneda.obj U)) (ha : pointsToScheme B S hS U a ∈ W) :
    pointsMap B S hS (yoneda.obj U) q a ∈ Set.range
      (pointsMap B S hS _ (invariantSubspace B S hS q (Subobject.mk W.ι)).ι) := by
  have := _root_.AlgebraicGeometry.isOpenImmersion_subobjectMk_opens_arrow W
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS (Subobject.mk W.ι) inferInstance
  obtain ⟨k, hksq⟩ := exists_isPullback_yoneda_presentation B S hS hq _ hW i e hei
  have hfac : ((Subobject.underlyingIso W.ι).inv ≫ e.inv) ≫
      (BigFppfOver.toScheme B S hS).map i = W.ι := by
    rw [← hei, Category.assoc, e.inv_hom_id_assoc, Subobject.underlyingIso_arrow]
  obtain ⟨b, hb⟩ := surjective_pointsToScheme B S hS V
    (((Subobject.underlyingIso W.ι).inv ≫ e.inv) ⟨pointsToScheme B S hS U a, ha⟩)
  have hba : pointsMap B S hS (yoneda.obj V) (yoneda.map i) b = a := by
    refine injective_pointsToScheme B S hS U ?_
    rw [pointsToScheme_pointsMap_yoneda, hb]
    exact congrArg (fun f : (W : Scheme.{u}) ⟶ _ ↦ f ⟨pointsToScheme B S hS U a, ha⟩) hfac
  refine ⟨pointsMap B S hS (yoneda.obj V) k b, ?_⟩
  rw [← pointsMap_comp_apply, hksq.w, pointsMap_comp_apply, hba]

/-- Let `U ⟶ F` be a finite étale surjective morphism from a quasi-separated scheme to an algebraic
space. Then every point of codimension zero of `F` lies in an open subspace that is a scheme. -/
theorem exists_isRepresentable_isOpenSubspace_mem_range
    (hF : IsAlgebraicSpace B S hS F) (q : yoneda.obj U ⟶ F)
    (hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    (hqfinite : IsFinite B S hS q) (hqetale : IsEtale B S hS q)
    (hqsurj : IsSurjective B S hS q) (x : points B S hS F)
    (hx : localRingDimension B S hS x = 0) :
    ∃ G : Subfunctor F, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
      x ∈ Set.range (pointsMap B S hS G.toFunctor G.ι) := by
  have hqsurj' := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U q).2 hqsurj
  have hqfinite' := ((isFinite_iff_representable B S hS q
    (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) hF).mp hqfinite).2
  obtain ⟨a, rfl⟩ := hqsurj x
  obtain ⟨W, hW, ha, hinv⟩ := exists_isAffineOpen_isInvariantSubscheme_mem B S hS hF hUqs
    hqfinite' hqetale hqsurj' a hx
  obtain ⟨hopen, hrep⟩ := isOpenSubspace_and_isRepresentable_invariantSubspace B S hS hF q hqsurj'
    (presheaf_etale_of_isEtale B S hS hqetale) hqfinite' W hW hinv
  exact ⟨_, hopen, hrep, pointsMap_mem_range_invariantSubspace B S hS hqsurj' W hinv a ha⟩

variable (F)

/-- Let the algebraic space `F` have a finite étale surjective morphism from a quasi-separated
scheme. Then every point of codimension zero of `F` lies in the schematic locus of `F` (Stacks
0BAS). -/
@[stacks 0BAS "codimension-zero points"]
theorem codimensionZero_mem_schematicLocus (hF : IsAlgebraicSpace B S hS F)
    (hcover : ∃ (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F),
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) ∧
      IsFinite B S hS q ∧ IsEtale B S hS q ∧ IsSurjective B S hS q)
    (x : points B S hS F) (hx : localRingDimension B S hS x = 0) :
    x ∈ Set.range (pointsMap B S hS (schematicLocus B S hS F).toFunctor
      (schematicLocus B S hS F).ι) := by
  obtain ⟨U, q, hUqs, hqfinite, hqetale, hqsurj⟩ := hcover
  obtain ⟨G, hGopen, hGrep, hxG⟩ :=
    exists_isRepresentable_isOpenSubspace_mem_range B S hS hF q hUqs hqfinite hqetale hqsurj x hx
  exact range_pointsMap_ι_le_schematicLocus B S hS G hGopen hGrep hxG

end AlgebraicGeometry.Space
