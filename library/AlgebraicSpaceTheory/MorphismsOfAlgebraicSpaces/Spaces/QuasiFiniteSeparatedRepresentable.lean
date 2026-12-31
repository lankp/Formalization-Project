/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteSeparatedRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleSplitting
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import Preliminaries.Tags.StacksAttribute

/-!
# Separated locally quasi-finite morphisms are representable

An algebraic space with a separated and locally quasi-finite morphism to a scheme is a scheme. A
separated and locally quasi-finite morphism of algebraic spaces is representable by schemes.

## References

* [Stacks Project, Tag 03XX](https://stacks.math.columbia.edu/tag/03XX)
* [Stacks Project, Tag 0418](https://stacks.math.columbia.edu/tag/0418)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open DCAG.SeparationLocal (openObj openObjHom)

universe u

namespace AlgebraicGeometry.Space

/-- Every point of a scheme, regarded as an algebraic space, lies in an affine open subscheme. -/
private theorem exists_affine_open_chart
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : BigFppfOver B S hS) (x : points B S hS (yoneda.obj U)) :
    ∃ (A : BigFppfOver B S hS) (i : A ⟶ U),
      IsAffine ((BigFppfOver.toScheme B S hS).obj A) ∧
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
      ∃ a : points B S hS (yoneda.obj A),
        pointsMap B S hS (yoneda.obj A) (yoneda.map i) a = x := by
  obtain ⟨O, hO, hxO, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := (BigFppfOver.toScheme B S hS).obj U) (x := pointsToScheme B S hS U x) (U := ⊤) trivial
  refine ⟨openObj B S hS U O.ι, openObjHom B S hS U O.ι, hO,
    inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion O.ι),
    (schemePointRepresentative B S hS (openObj B S hS U O.ι) ⟨_, hxO⟩).class B S hS _,
    injective_pointsToScheme B S hS U ?_⟩
  rw [pointsToScheme_pointsMap_yoneda]
  exact congrArg O.ι (schemePointRepresentative_point B S hS (openObj B S hS U O.ι) ⟨_, hxO⟩)

/-- A finite morphism of algebraic spaces is quasi-affine. -/
private theorem isQuasiAffineHom_of_isFinite
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : IsFinite B S hS f) : IsQuasiAffineHom B S hS f := by
  intro Z g
  obtain ⟨W, p, i, hW, _, hp⟩ := hf Z.obj Z.property g
  exact ⟨W, inferInstance, ⟨hp.flip.isoPullback⟩⟩

/-- Let `f : X ⟶ Y` be separated and locally quasi-finite, and let `x` be a point of `X`. There are
an étale morphism `U ⟶ Y` and an open subspace of `U ×_Y X` that is finite over `U` and contains a
point over `x`. -/
private theorem exists_etale_finite_neighborhood
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyQuasiFinite B S hS f) (hs : IsSeparated B S hS f)
    (x : points B S hS X) :
    ∃ (U : AlgebraicSpaces B S hS) (g : U.obj ⟶ Y) (V : Subfunctor (pullback g f)),
      IsEtale B S hS g ∧ IsOpenSubspace B S hS V ∧
      IsFinite B S hS (V.ι ≫ pullback.fst g f) ∧
      ∃ v : points B S hS V.toFunctor,
        pointsMap B S hS V.toFunctor (V.ι ≫ pullback.snd g f) v = x := by
  obtain ⟨U, g, u, W, V, hg, _, _, _, hV, _, _, _, hfin, v, hv, _⟩ :=
    exists_etale_finite_clopen_part B S hS
      (X := (⟨X, hX⟩ : AlgebraicSpaces B S hS)) (Y := (⟨Y, hY⟩ : AlgebraicSpaces B S hS))
      (ObjectProperty.homMk f) x
      (fun U V a b h ha hb hw ↦ (hf U V a b h ha hb hw).1) hs
      (isQuasiFiniteAt_of_isLocallyQuasiFinite B S hS hX hf x)
  exact ⟨U, g.hom, V, hg, hV, hfin, v, hv⟩

/-- Let `f : X ⟶ Y` be separated and locally quasi-finite, and let `x` be a point of `X`. There are
an étale morphism `A ⟶ Y` from an affine scheme and an affine open subscheme of `A ×_Y X` that is
finite over `A` and contains a point over `x`. -/
private theorem exists_finite_affine_open_after_etale
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyQuasiFinite B S hS f) (hs : IsSeparated B S hS f)
    (x : points B S hS X) :
    ∃ (A C : BigFppfOver B S hS) (a : yoneda.obj A ⟶ Y) (p : C ⟶ A)
      (j : yoneda.obj C ⟶ pullback a f),
      IsAffine ((BigFppfOver.toScheme B S hS).obj A) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj C) ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      IsOpenImmersion B S hS j ∧
      _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p) ∧
      j ≫ pullback.fst a f = yoneda.map p ∧
      ∃ c : points B S hS (yoneda.obj C),
        pointsMap B S hS (yoneda.obj C) (j ≫ pullback.snd a f) c = x := by
  obtain ⟨U, g, V, hg, hV, hfin, v, hv⟩ :=
    exists_etale_finite_neighborhood B S hS hX hY f hf hs x
  obtain ⟨A, a, hA, ha, z, hz⟩ := exists_affine_etale_chart_at_point B S hS U.obj U.property
    (pointsMap B S hS V.toFunctor (V.ι ≫ pullback.fst g f) v)
  obtain ⟨C, p, i, hC, hpfin, hp⟩ := hfin A hA a
  let r : pullback (a ≫ g) f ⟶ pullback g f :=
    pullback.lift (pullback.fst (a ≫ g) f ≫ a) (pullback.snd (a ≫ g) f)
      (by simp only [Category.assoc, pullback.condition])
  have hr : IsPullback r (pullback.fst (a ≫ g) f) (pullback.fst g f) a := by
    have houter : IsPullback (r ≫ pullback.snd g f) (pullback.fst (a ≫ g) f)
        f (a ≫ g) := by
      simpa only [r, pullback.lift_snd] using (IsPullback.of_hasPullback (a ≫ g) f).flip
    exact houter.of_right (by simp only [r, pullback.lift_fst])
      (IsPullback.of_hasPullback g f).flip
  let j : yoneda.obj C ⟶ pullback (a ≫ g) f := hr.lift (i ≫ V.ι) (yoneda.map p) hp.w
  have hjr : j ≫ r = i ≫ V.ι := hr.lift_fst _ _ _
  have hjsnd : j ≫ pullback.snd (a ≫ g) f = i ≫ V.ι ≫ pullback.snd g f := by
    simpa only [r, Category.assoc, pullback.lift_snd] using
      congrArg (fun k ↦ k ≫ pullback.snd g f) hjr
  obtain ⟨c, hcv, _⟩ := exists_points_of_isPullback B S hS hp v z hz.symm
  refine ⟨A, C, a ≫ g, p, j, hA, hC, hg A a ha,
    presheaf_of_isPullback B S hS (hp.of_bot' hr) hV.2, hpfin,
    hr.lift_snd _ _ _, c, ?_⟩
  rwa [hjsnd, pointsMap_comp_apply, hcv]

/-- An algebraic space is a scheme if every point lies in an open subspace that is a scheme. -/
private theorem isRepresentable_of_schematic_neighborhoods
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (h : ∀ x : points B S hS X, ∃ V : Subfunctor X,
      IsOpenSubspace B S hS V ∧ V.toFunctor.IsRepresentable ∧
        x ∈ Set.range (pointsMap B S hS V.toFunctor V.ι)) :
    X.IsRepresentable := by
  let _ : TopologicalSpace (points B S hS X) := pointTopology B S hS X
  obtain ⟨hL, hLrep⟩ :=
    isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace B S hS hX
  have hsurj : Function.Surjective (pointsMap B S hS (schematicLocus B S hS X).toFunctor
      (schematicLocus B S hS X).ι) := by
    intro x
    obtain ⟨V, hV, hrep, v, hv⟩ := h x
    have hle : V ≤ schematicLocus B S hS X := le_schematicLocus B S hS X V hV hrep
    refine ⟨pointsMap B S hS V.toFunctor (Subfunctor.homOfLe hle) v, ?_⟩
    rwa [← pointsMap_comp_apply, Subfunctor.homOfLe_ι]
  have htop : IsOpenSubspace B S hS (⊤ : Subfunctor X) :=
    ⟨isAlgebraicSpace_of_relativelyRepresentable B S hS (⊤ : Subfunctor X).ι
      (Functor.relativelyRepresentable.of_isIso yoneda (⊤ : Subfunctor X).ι) hX,
      isOpenImmersion_of_isIso B S hS (⊤ : Subfunctor X).ι⟩
  have hLt : schematicLocus B S hS X = ⊤ := by
    let e := openSubspacesOrderIso B S hS X hX
    have he : e ⟨schematicLocus B S hS X, hL⟩ = e ⟨⊤, htop⟩ := by
      apply SetLike.coe_injective
      change (e ⟨schematicLocus B S hS X, hL⟩).1 = (e ⟨⊤, htop⟩).1
      dsimp only [e]
      rw [openSubspacesOrderIso_apply, openSubspacesOrderIso_apply,
        Set.range_eq_univ.mpr hsurj,
        Set.range_eq_univ.mpr (pointsMap_surjective_of_isIso B S hS _)]
    exact congrArg Subtype.val (e.injective he)
  have _ : IsIso (schematicLocus B S hS X).ι :=
    (Subfunctor.eq_top_iff_isIso (schematicLocus B S hS X)).mp hLt
  exact isRepresentable_of_natIso _ (asIso (schematicLocus B S hS X).ι)

/-- The image of an open immersion of algebraic spaces is an open subspace. -/
private theorem isOpenSubspace_range
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsOpenImmersion B S hS f) :
    IsOpenSubspace B S hS (Subfunctor.range f) := by
  have _ := mono_of_isOpenImmersion B S hS f hf
  have hi : IsOpenImmersion B S hS (Subfunctor.range f).ι := by
    apply (MorphismProperty.cancel_left_of_respectsIso _ (Subfunctor.toRange f) _).mp
    simpa only [Subfunctor.toRange_ι] using hf
  exact ⟨isAlgebraicSpace_of_relativelyRepresentable B S hS _ hi.1 hY, hi⟩

/-- A finite morphism of schemes is finite as a morphism of algebraic spaces. -/
private theorem isFinite_yoneda_map
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {C A : BigFppfOver B S hS} (p : C ⟶ A)
    (hp : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p)) :
    IsFinite B S hS (yoneda.map p) := by
  let Q := MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have h : Q.presheaf (yoneda.map p) :=
    presheaf_yoneda_map_of_inverseImage B S hS
      (P := @_root_.AlgebraicGeometry.IsFinite.{u}) inferInstance p hp
  intro U hU a
  obtain ⟨V, q, i, hs⟩ := h.rep a
  have hq : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map q) :=
    h.property a i q hs
  exact ⟨V, q, i, isAffine_of_isAffineHom
    ((BigFppfOver.toScheme B S hS).map q), hq, hs⟩

/-- Let `j` be an open immersion and `q` a morphism to a scheme such that `j ≫ q` is a finite
morphism of schemes. Then `q` is quasi-affine on the image of `j`. -/
private theorem isQuasiAffineHom_range_ι_comp
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {C A : BigFppfOver B S hS} {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (j : yoneda.obj C ⟶ P) [Mono j] (q : P ⟶ yoneda.obj A) (p : C ⟶ A)
    (hp : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map p))
    (h : j ≫ q = yoneda.map p) :
    IsQuasiAffineHom B S hS ((Subfunctor.range j).ι ≫ q) := by
  have he : Subfunctor.toRange j ≫ (Subfunctor.range j).ι ≫ q = yoneda.map p := by
    rw [Subfunctor.toRange_ι_assoc, h]
  have hpb : IsPullback (inv (Subfunctor.toRange j)) ((Subfunctor.range j).ι ≫ q)
      (yoneda.map p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [← he, IsIso.inv_hom_id_assoc, Category.comp_id]⟩
  exact isQuasiAffineHom_of_isFinite B S hS _
    (isFinite_of_isPullback B S hS hpb (isFinite_yoneda_map B S hS p hp))

/-- An algebraic space with a separated and locally quasi-finite morphism to an affine scheme is a
scheme. -/
private theorem isRepresentable_over_affine
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS) (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (f : X ⟶ yoneda.obj T) (hlqf : IsLocallyQuasiFinite B S hS f)
    (hsep : IsSeparated B S hS f) : X.IsRepresentable := by
  apply isRepresentable_of_schematic_neighborhoods B S hS X hX
  intro x
  obtain ⟨A, C, a, p, j, hA, hC, ha, hj, hp, hjp, c, hc⟩ :=
    exists_finite_affine_open_after_etale B S hS hX
      (isAlgebraicSpace_yoneda B S hS T) f hlqf hsep x
  obtain ⟨t, rfl⟩ := yoneda.map_surjective a
  have ht : _root_.AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map t) :=
    MorphismProperty.of_relative_map
      (P := MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) ha
  have _ := mono_of_isOpenImmersion B S hS j hj
  have hV : IsOpenSubspace B S hS (Subfunctor.range j) :=
    isOpenSubspace_range B S hS
      (isAlgebraicSpace_pullback B S hS (yoneda.map t) f
        (isAlgebraicSpace_yoneda B S hS A) hX
        (isAlgebraicSpace_yoneda B S hS T)) j hj
  have hVqa := isQuasiAffineHom_range_ι_comp B S hS j _ p hp hjp
  obtain ⟨hUopen, -, hUrep⟩ :=
    isOpenSubspace_isQuasiCompactSpace_isRepresentable_image (B := B) (S := S) (hS := hS)
      (T := T) (T' := A) hT hA (t := t) ht hX hsep hlqf (Subfunctor.range j) hV hVqa
  refine ⟨_, hUopen, hUrep, ?_⟩
  rw [range_pointsMap_ι_openSubspaceOfPoints]
  refine ⟨pointsMap B S hS (yoneda.obj C) (Subfunctor.toRange j) c, ?_⟩
  rwa [← pointsMap_comp_apply, Subfunctor.toRange_ι_assoc]

/-- Let `f : X ⟶ T` be a morphism and `g : Z ⟶ T` an open immersion that contains the image of a
point `x` of `X`. If `X ×_T Z` is a scheme, then `x` lies in an open subspace of `X` that is a
scheme. -/
private theorem exists_schematic_neighborhood_of_isOpenImmersion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X T Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ T)
    (g : Z ⟶ T) (hg : IsOpenImmersion B S hS g) [(pullback f g).IsRepresentable]
    (x : points B S hS X) (z : points B S hS Z)
    (h : pointsMap B S hS X f x = pointsMap B S hS Z g z) :
    ∃ V : Subfunctor X, IsOpenSubspace B S hS V ∧ V.toFunctor.IsRepresentable ∧
      x ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) := by
  have hfst : IsOpenImmersion B S hS (pullback.fst f g) :=
    presheaf_of_isPullback B S hS (IsPullback.of_hasPullback f g).flip hg
  have _ := mono_of_isOpenImmersion B S hS (pullback.fst f g) hfst
  refine ⟨Subfunctor.range (pullback.fst f g), isOpenSubspace_range B S hS hX _ hfst,
    isRepresentable_of_natIso _ (asIso (Subfunctor.toRange (pullback.fst f g))), ?_⟩
  obtain ⟨w, hw, _⟩ := exists_points_of_isPullback B S hS
    (IsPullback.of_hasPullback f g) x z h
  refine ⟨pointsMap B S hS (pullback f g) (Subfunctor.toRange (pullback.fst f g)) w, ?_⟩
  rwa [← pointsMap_comp_apply, Subfunctor.toRange_ι]

/-- An algebraic space with a separated and locally quasi-finite morphism to a scheme is a scheme.
-/
@[stacks 03XX]
theorem isRepresentable_of_locallyQuasiFinite_separated
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (hT : IsAlgebraicSpace B S hS T)
    (f : X ⟶ T)
    (hTrep : T.IsRepresentable)
    (hlqf : IsLocallyQuasiFinite B S hS f)
    (hsep : IsSeparated B S hS f) :
    X.IsRepresentable := by
  apply isRepresentable_of_schematic_neighborhoods B S hS X hX
  intro x
  obtain ⟨y, hy⟩ := pointsMap_surjective_of_isIso B S hS T.reprW.hom
    (pointsMap B S hS X f x)
  obtain ⟨A, i, hA, hi, a, ha⟩ := exists_affine_open_chart B S hS T.reprX y
  have hg : IsOpenImmersion B S hS (yoneda.map i ≫ T.reprW.hom) :=
    MorphismProperty.RespectsIso.postcomp _ T.reprW.hom (yoneda.map i)
      (presheaf_yoneda_map_of_inverseImage B S hS inferInstance i hi)
  have hga : pointsMap B S hS (yoneda.obj A) (yoneda.map i ≫ T.reprW.hom) a =
      pointsMap B S hS X f x := by
    rw [pointsMap_comp_apply, ha, hy]
  have hP : IsAlgebraicSpace B S hS (pullback f (yoneda.map i ≫ T.reprW.hom)) :=
    isAlgebraicSpace_pullback B S hS f (yoneda.map i ≫ T.reprW.hom) hX
      (isAlgebraicSpace_yoneda B S hS A) hT
  have hlqf' : IsLocallyQuasiFinite B S hS
      (pullback.snd f (yoneda.map i ≫ T.reprW.hom)) :=
    IsLocallyQuasiFinite.of_isPullback B S hS
      (IsPullback.of_hasPullback f (yoneda.map i ≫ T.reprW.hom)).flip hX hT hlqf
  have hsep' : IsSeparated B S hS (pullback.snd f (yoneda.map i ≫ T.reprW.hom)) :=
    isSeparated_pullback B S hS f (yoneda.map i ≫ T.reprW.hom) hsep
  have _ : (pullback f (yoneda.map i ≫ T.reprW.hom)).IsRepresentable :=
    isRepresentable_over_affine B S hS A hA _ hP
      (pullback.snd f (yoneda.map i ≫ T.reprW.hom)) hlqf' hsep'
  exact exists_schematic_neighborhood_of_isOpenImmersion B S hS hX f _ hg x a hga.symm

/-- A separated and locally quasi-finite morphism of algebraic spaces is representable by schemes.
-/
@[stacks 0418]
theorem relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyQuasiFinite B S hS f)
    (hs : IsSeparated B S hS f) :
    yoneda.relativelyRepresentable f := by
  rw [yoneda_relativelyRepresentable_iff_pullback_representable]
  intro U ξ
  have hU : IsAlgebraicSpace B S hS (yoneda.obj U) := isAlgebraicSpace_yoneda B S hS U
  have hP : IsAlgebraicSpace B S hS (pullback f (yonedaEquiv.symm ξ)) :=
    isAlgebraicSpace_pullback B S hS f (yonedaEquiv.symm ξ) hX hU hY
  have hrep : (pullback f (yonedaEquiv.symm ξ)).IsRepresentable :=
    isRepresentable_of_locallyQuasiFinite_separated B S hS _ (yoneda.obj U) hP hU
      (pullback.snd f (yonedaEquiv.symm ξ)) inferInstance
      (IsLocallyQuasiFinite.of_isPullback B S hS
        (IsPullback.of_hasPullback f (yonedaEquiv.symm ξ)).flip hX hY hf)
      (isSeparated_pullback B S hS f (yonedaEquiv.symm ξ) hs)
  exact isRepresentable_of_natIso (pullback f (yonedaEquiv.symm ξ))
    (pullbackSymmetry f (yonedaEquiv.symm ξ))

end AlgebraicGeometry.Space

end
