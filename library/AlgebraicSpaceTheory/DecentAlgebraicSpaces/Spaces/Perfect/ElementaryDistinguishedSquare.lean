/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ElementaryDistinguishedSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleImageFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable

/-!
# Elementary distinguished squares of algebraic spaces

An elementary distinguished square on an algebraic space `W` consists of an open subspace `U ⊆ W`
and an étale morphism `V ⟶ W` that is an isomorphism over the reduced closed subspace on the
complement of `U`.  A property of quasi-compact and quasi-separated algebraic spaces that holds for
affine schemes and passes along these squares holds for all of them.

## Main definitions

* `AlgebraicGeometry.Space.IsElementaryDistinguishedSquare`: elementary distinguished squares
  (Stacks 08GM).

## Main results

* `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_preimage`: base change (Stacks 08GN).
* `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_openRestriction`: restriction to open
  subspaces (Stacks 08GN).

## Implementation notes

The space `U ×_W V` of the source is the preimage of `U` in `V`.  That `f : V ⟶ W` is an
isomorphism over a subspace `T` says that every section of `T` is the image of exactly one section
of `V` (`CategoryTheory.Subfunctor.isIso_fromPreimage_iff`).

## References

* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
* [Stacks Project, Tag 08GN](https://stacks.math.columbia.edu/tag/08GN)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe w v u' u

/-- A morphism `f` of functors to types is an isomorphism over a subfunctor `T` of its target if
and only if every section of `T` is the image of exactly one section. -/
theorem CategoryTheory.Subfunctor.isIso_fromPreimage_iff {C : Type u'} [Category.{v} C]
    {X Y : C ⥤ Type w} (f : X ⟶ Y) (T : Subfunctor Y) :
    IsIso (T.fromPreimage f) ↔ ∀ c, ∀ b ∈ T.obj c, ∃! a : X.obj c, f.app c a = b := by
  simp only [NatTrans.isIso_iff_isIso_app, isIso_iff_bijective]
  refine forall_congr' fun c ↦ ⟨fun h b hb ↦ ?_, fun h ↦ ⟨fun a a' haa ↦ ?_, fun b ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := h.2 ⟨b, hb⟩
    refine ⟨a.1, congrArg Subtype.val ha, fun a' ha' ↦ ?_⟩
    have hmem : a' ∈ (T.preimage f).obj c := (ha' ▸ hb : f.app c a' ∈ T.obj c)
    exact congrArg Subtype.val (h.1 (a₁ := ⟨a', hmem⟩) (a₂ := a)
      ((Subtype.ext ha' : (T.fromPreimage f).app c ⟨a', hmem⟩ = ⟨b, hb⟩).trans ha.symm))
  · exact Subtype.ext ((h _ a.2).unique rfl (congrArg Subtype.val haa).symm)
  · obtain ⟨a, ha, -⟩ := h b.1 b.2
    exact ⟨⟨a, (ha ▸ b.2 : f.app c a ∈ T.obj c)⟩, Subtype.ext ha⟩

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- **Stacks 08GM**.  An open subspace `U` of an algebraic space `W` and an étale morphism `f : V ⟶
W` form an elementary distinguished square if `f` is an isomorphism over the reduced closed
subspace on the complement of `U`. -/
@[stacks 08GM]
structure IsElementaryDistinguishedSquare (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W) : Prop where
  /-- The source `V` is an algebraic space. -/
  isAlgebraicSpace : IsAlgebraicSpace B S hS V
  /-- The subfunctor `U` is an open subspace. -/
  isOpenSubspace : IsOpenSubspace B S hS U
  /-- The morphism `f` is étale. -/
  isEtale : IsEtale B S hS f
  /-- The complement of the points of `U` is closed. -/
  isClosedComplement : IsClosed (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ
  /-- The morphism `f` is an isomorphism over the reduced closed subspace on the complement
  of `U`. -/
  isIsoOverComplement :
    IsIso ((reducedClosedSubspace B S hS W hW
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ isClosedComplement).fromPreimage f)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism `p : W' ⟶ W` that maps the closed set `Z'` into the closed set `Z` maps the reduced
closed subspace on `Z'` into the one on `Z`. -/
private theorem reducedClosedSubspace_le_preimage {W W' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (hW' : IsAlgebraicSpace B S hS W') (p : W' ⟶ W)
    {Z : Set (points B S hS W)} (hZ : IsClosed Z) {Z' : Set (points B S hS W')} (hZ' : IsClosed Z')
    (h : Z' ⊆ pointsMap B S hS W' p ⁻¹' Z) :
    reducedClosedSubspace B S hS W' hW' Z' hZ' ≤
      (reducedClosedSubspace B S hS W hW Z hZ).preimage p := by
  obtain ⟨g, hg⟩ := (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS W hW Z hZ
    (isAlgebraicSpace_reducedClosedSubspace B S hS W' hW' Z' hZ')
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS W' hW' Z' hZ')
    ((reducedClosedSubspace B S hS W' hW' Z' hZ').ι ≫ p)).2 (by
      rintro _ ⟨x, rfl⟩
      rw [pointsMap_comp_apply]
      exact h ((range_pointsMap_ι_reducedClosedSubspace B S hS W' hW' Z' hZ').subset ⟨x, rfl⟩))
  intro c b hb
  have hgb : (g.app c ⟨b, hb⟩).1 = p.app c b :=
    congrArg (fun φ : (reducedClosedSubspace B S hS W' hW' Z' hZ').toFunctor ⟶ W ↦
      φ.app c ⟨b, hb⟩) hg
  exact (hgb ▸ (g.app c ⟨b, hb⟩).2 : p.app c b ∈ _)

/-! ### Base change -/

/-- The points of the preimage of a subspace are the preimage of its points. -/
private theorem range_pointsMap_preimage_ι {W W' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : W' ⟶ W)
    (U : Subfunctor W) : Set.range (pointsMap B S hS _ (U.preimage p).ι) =
      pointsMap B S hS W' p ⁻¹' Set.range (pointsMap B S hS _ U.ι) := by
  simpa only [Set.image_univ, Set.preimage_univ] using
    (preimage_image_pointsMap_of_isPullback B S hS (Subfunctor.isPullback_preimage p U)
      Set.univ).symm

/-- **Stacks 08GN, part (2)**.  The base change of an elementary distinguished square along a
morphism of algebraic spaces is an elementary distinguished square. -/
@[stacks 08GN "base_change"]
theorem isElementaryDistinguishedSquare_preimage (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {W V W' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (hW' : IsAlgebraicSpace B S hS W') (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) (p : W' ⟶ W) :
    IsElementaryDistinguishedSquare B S hS hW' (U.preimage p) (Limits.pullback.snd f p) := by
  have hr := range_pointsMap_preimage_ι B S hS p U
  have hP := isAlgebraicSpace_pullback B S hS f p h.isAlgebraicSpace hW' hW
  have hc : IsClosed (Set.range (pointsMap B S hS (U.preimage p).toFunctor (U.preimage p).ι))ᶜ := by
    rw [hr, ← Set.preimage_compl]
    exact h.isClosedComplement.preimage (continuous_pointsMap B S hS p)
  refine ⟨hP, isOpenSubspace_preimage B S hS p U hW hW' h.isOpenSubspace,
    isEtale_of_isPullback B S hS (X' := ⟨_, hP⟩) (X := ⟨V, h.isAlgebraicSpace⟩) (Z := ⟨W', hW'⟩)
      (Y := ⟨W, hW⟩) (ObjectProperty.homMk (Limits.pullback.fst f p)) (ObjectProperty.homMk _)
      (ObjectProperty.homMk f) (ObjectProperty.homMk p) (IsPullback.of_map_of_faithful
        (ObjectProperty.ι _) (IsPullback.of_hasPullback f p)) h.isEtale, hc,
    (Subfunctor.isIso_fromPreimage_iff _ _).2 fun c b hb ↦ ?_⟩
  have hsq := (Limits.Types.isPullback_iff _ _ _ _).1
    ((IsPullback.of_hasPullback f p).map ((evaluation _ _).obj c))
  obtain ⟨a, ha, huniq⟩ := (Subfunctor.isIso_fromPreimage_iff f _).1 h.isIsoOverComplement c _
    (reducedClosedSubspace_le_preimage B S hS hW hW' p h.isClosedComplement hc
      (by rw [hr, Set.preimage_compl]) c hb)
  obtain ⟨x, hx, hxb⟩ := hsq.2.2 a b ha
  refine ⟨x, hxb, fun y hy ↦ hsq.2.1 _ _ ⟨(huniq _ ?_).trans hx.symm, hy.trans hxb.symm⟩⟩
  exact (ConcreteCategory.congr_hom hsq.1 y).trans (congrArg (fun z ↦ p.app c z)
    (hy : (Limits.pullback.snd f p).app c y = b))

/-! ### Restriction to open subspaces -/

/-- Let `f : V ⟶ W` be an isomorphism over a subspace `T`.  Then the points of `V` over a point of
`T` are equal. -/
private theorem eq_of_pointsMap_eq_of_isIso_fromPreimage {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : V ⟶ W} {T : Subfunctor W} [IsIso (T.fromPreimage f)] {x y : points B S hS V}
    (hx : pointsMap B S hS V f x ∈ Set.range (pointsMap B S hS _ T.ι))
    (h : pointsMap B S hS V f x = pointsMap B S hS V f y) : x = y := by
  obtain ⟨t, ht⟩ := hx
  have sq := Subfunctor.isPullback_preimage f T
  obtain ⟨x', hx', rfl⟩ := exists_points_of_isPullback B S hS sq t x ht
  obtain ⟨y', hy', rfl⟩ := exists_points_of_isPullback B S hS sq t y (ht.trans h)
  have : Mono (T.fromPreimage f) := IsIso.mono_of_iso _
  rw [pointsMap_injective_of_mono B S hS (T.fromPreimage f) (hx'.trans hy'.symm)]

/-- Let `U ⊆ U' ⊆ W'` be subspaces of `W`.  A point of `W'` lies in `U'`, as a subspace of `W'`, if
and only if its image in `W` lies in `U'`. -/
theorem mem_range_pointsMap_range_homOfLe_iff {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U W' : Subfunctor W} (h : U ≤ W') (x : points B S hS W'.toFunctor) :
    x ∈ Set.range (pointsMap B S hS _ (Subfunctor.range (Subfunctor.homOfLe h)).ι) ↔
      pointsMap B S hS _ W'.ι x ∈ Set.range (pointsMap B S hS _ U.ι) := by
  have hr : Subfunctor.toRange (Subfunctor.homOfLe h) ≫
      (Subfunctor.range (Subfunctor.homOfLe h)).ι ≫ W'.ι = U.ι := by
    rw [← Category.assoc, Subfunctor.toRange_ι, Subfunctor.homOfLe_ι]
  have hs := pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange (Subfunctor.homOfLe h))
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨z, by rw [← hr, pointsMap_comp_apply, pointsMap_comp_apply]⟩
  · rintro ⟨z, hz⟩
    refine ⟨pointsMap B S hS _ (Subfunctor.toRange (Subfunctor.homOfLe h)) z,
      pointsMap_injective_of_mono B S hS W'.ι ?_⟩
    rw [← hz, ← hr, pointsMap_comp_apply, pointsMap_comp_apply]

/-- Let `f : V ⟶ W` be an isomorphism over a subspace `T`.  Then a morphism to `W` whose sections
lie in `T` lifts to `V`, and its points lie in `T`. -/
private theorem exists_lift_of_isIso_fromPreimage {W V F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : V ⟶ W} {T : Subfunctor W} [IsIso (T.fromPreimage f)] (h : F ⟶ W)
    (hT : Subfunctor.range h ≤ T) :
    ∃ g : F ⟶ V, g ≫ f = h ∧ ∀ x, pointsMap B S hS F h x ∈ Set.range (pointsMap B S hS _ T.ι) := by
  have hk : T.lift h hT ≫ T.ι = h := Subfunctor.lift_ι _ _
  refine ⟨T.lift h hT ≫ inv (T.fromPreimage f) ≫ (T.preimage f).ι, ?_, fun x ↦
    ⟨pointsMap B S hS F (T.lift h hT) x, by rw [← pointsMap_comp_apply, hk]⟩⟩
  rw [Category.assoc, Category.assoc, ← Subfunctor.fromPreimage_ι T f, IsIso.inv_hom_id_assoc, hk]

/-- Let `(U, f : V ⟶ W)` be an elementary distinguished square and `W' ⊆ W` the union of an open
subspace `U' ⊇ U` and the image of an open subspace `V' ⊆ V`.  Then `V' ⟶ W'` is an isomorphism
over the reduced closed subspace on the complement of `U'`. -/
private theorem isIso_fromPreimage_of_openRestriction {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hW : IsAlgebraicSpace B S hS W} {U : Subfunctor W} {f : V ⟶ W}
    (hsq : IsElementaryDistinguishedSquare B S hS hW U f) {V' : Subfunctor V}
    (hV' : IsOpenSubspace B S hS V') {U' W' : Subfunctor W} (hUU' : U ≤ U') (hU'W' : U' ≤ W')
    (hW' : IsAlgebraicSpace B S hS W'.toFunctor) {f' : V'.toFunctor ⟶ W'.toFunctor}
    (hf' : f' ≫ W'.ι = V'.ι ≫ f)
    (hr : Set.range (pointsMap B S hS _ W'.ι) ⊆ Set.range (pointsMap B S hS _ U'.ι) ∪
      Set.range (pointsMap B S hS _ (V'.ι ≫ f)))
    (hc : IsClosed (Set.range (pointsMap B S hS _
      (Subfunctor.range (Subfunctor.homOfLe hU'W')).ι))ᶜ) :
    IsIso ((reducedClosedSubspace B S hS _ hW' _ hc).fromPreimage f') := by
  have := hsq.isIsoOverComplement
  have hf := (Subfunctor.isIso_fromPreimage_iff f _).1 this
  have hle := reducedClosedSubspace_le_preimage B S hS hW hW' W'.ι hsq.isClosedComplement hc
    fun x hx ⟨u, hu⟩ ↦ hx ((mem_range_pointsMap_range_homOfLe_iff B S hS hU'W' x).2
      ⟨pointsMap B S hS _ (Subfunctor.homOfLe hUU') u,
        by rw [← pointsMap_comp_apply, Subfunctor.homOfLe_ι, hu]⟩)
  let T := reducedClosedSubspace B S hS _ hW' _ hc
  let T₀ := reducedClosedSubspace B S hS W hW _ hsq.isClosedComplement
  obtain ⟨g, hg, hT₀⟩ := exists_lift_of_isIso_fromPreimage B S hS (f := f) (T := T₀) (T.ι ≫ W'.ι)
    (by rintro c _ ⟨x, rfl⟩; exact hle c x.2)
  obtain ⟨g', hg'⟩ := (factorsThrough_openSubspace_iff_points B S hS hsq.isAlgebraicSpace
    (isAlgebraicSpace_reducedClosedSubspace B S hS _ hW' _ hc) V' hV' g).2 (by
      rintro _ ⟨t, rfl⟩
      have hgt : pointsMap B S hS _ f (pointsMap B S hS _ g t) =
          pointsMap B S hS _ W'.ι (pointsMap B S hS _ T.ι t) := by
        rw [← pointsMap_comp_apply, hg, pointsMap_comp_apply]
      have ht := (range_pointsMap_ι_reducedClosedSubspace B S hS _ hW' _ hc).subset ⟨t, rfl⟩
      obtain hU | ⟨v, hv⟩ := hr ⟨pointsMap B S hS _ T.ι t, rfl⟩
      · exact absurd ((mem_range_pointsMap_range_homOfLe_iff B S hS hU'W' _).2 hU) ht
      · exact ⟨v, (eq_of_pointsMap_eq_of_isIso_fromPreimage B S hS (f := f) (T := T₀)
          (by rw [← pointsMap_comp_apply, hg]; exact hT₀ t)
          (by rw [hgt, ← hv, pointsMap_comp_apply])).symm⟩)
  have hval (c) (a : V'.toFunctor.obj c) : f.app c a.1 = (f'.app c a).1 :=
    congrArg (fun φ : V'.toFunctor ⟶ W ↦ φ.app c a) hf'.symm
  refine (Subfunctor.isIso_fromPreimage_iff _ _).2 fun c b hb ↦ ?_
  have ha : f.app c (g'.app c ⟨b, hb⟩).1 = b.1 :=
    (congrArg (fun φ : T.toFunctor ⟶ V ↦ f.app c (φ.app c ⟨b, hb⟩)) hg').trans
      (congrArg (fun φ : T.toFunctor ⟶ W ↦ φ.app c ⟨b, hb⟩) hg)
  exact ⟨g'.app c ⟨b, hb⟩, Subtype.ext ((hval c _).symm.trans ha), fun a h ↦ Subtype.ext
    ((hf c b.1 (hle c hb)).unique ((hval c a).trans (congrArg Subtype.val h)) ha)⟩

/-- **Stacks 08GN, restriction to open subspaces**.  Let `(U, f : V ⟶ W)` be an elementary
distinguished square, `U'` an open subspace of `W` with `U ⊆ U'` and `V'` an open subspace of
`V`.  Then `W' = U' ∪ f(V')` is an open subspace of `W`, and `U' ⊆ W'` and `V' ⟶ W'` form an
elementary distinguished square. -/
@[stacks 08GN "open_restriction"]
theorem isElementaryDistinguishedSquare_openRestriction (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (U : Subfunctor W) (f : V ⟶ W)
    (hsq : IsElementaryDistinguishedSquare B S hS hW U f)
    (V' : Subfunctor V) (hV' : IsOpenSubspace B S hS V')
    (U' : Subfunctor W) (hU' : IsOpenSubspace B S hS U') (hUU' : U ≤ U') :
    ∃ (W' : Subfunctor W) (hW' : IsOpenSubspace B S hS W') (hU'W' : U' ≤ W')
      (f' : V'.toFunctor ⟶ W'.toFunctor),
      (Set.range (pointsMap B S hS W'.toFunctor W'.ι) =
        Set.range (pointsMap B S hS U'.toFunctor U'.ι) ∪
          Set.range (pointsMap B S hS V'.toFunctor (V'.ι ≫ f))) ∧
      (f' ≫ W'.ι = V'.ι ≫ f) ∧
      IsElementaryDistinguishedSquare B S hS hW'.1
        (Subfunctor.range (Subfunctor.homOfLe hU'W')) f' := by
  have he : IsEtale B S hS (V'.ι ≫ f) :=
    isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace hV') hsq.isEtale
  obtain ⟨W', hW', hr⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hW _
    ((isOpen_range_pointsMap_of_isOpenImmersion B S hS U'.ι hU'.2).union
      (isOpen_range_pointsMap_of_isEtale B S hS _ hV'.1 hW he))
  have hU'W' : U' ≤ W' :=
    le_of_range_pointsMap_ι_subset B S hS hW' (hr ▸ Set.subset_union_left)
  obtain ⟨f', hf'⟩ := (factorsThrough_openSubspace_iff_points B S hS hW hV'.1 W' hW' (V'.ι ≫ f)).2
    (hr ▸ Set.subset_union_right)
  have hU'' := isOpenSubspace_of_le B S hS U' W' hU' hU'W'
  have hc := (isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hU''.2).isClosed_compl
  have : Mono W'.ι := inferInstance
  exact ⟨W', hW', hU'W', f', hr, hf', hV'.1, hU'',
    isEtale_of_comp_mono B S hS f' W'.ι (hf'.symm ▸ he), hc,
    isIso_fromPreimage_of_openRestriction B S hS hsq hV' hUU' hU'W' hW'.1 hf' hr.subset hc⟩

end AlgebraicGeometry.Space

end
