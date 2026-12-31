/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the criteria are proved from two lemmas on points.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints

/-!
# Criteria for a property tested on étale charts

Let `P` be a property of morphisms of schemes which is étale local on the source and target, stable
under composition and base change, and which holds for étale morphisms. A morphism of algebraic
spaces has `P` if `P` holds on every étale chart.

## Main results

* `AlgebraicGeometry.Space.isEtale_pullback_snd`: the base change of an étale morphism is étale.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_of_affine_baseChange`: `P` can be tested after
  base change to affine schemes.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_tfae`: nine criteria for `P`.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03MM](https://stacks.math.columbia.edu/tag/03MM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The base change of an étale morphism of algebraic spaces is étale. -/
theorem isEtale_pullback_snd {F G Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hZ : IsAlgebraicSpace B S hS Z) (g : Z ⟶ G) (f : F ⟶ G) (hg : IsEtale B S hS g) :
    IsEtale B S hS (pullback.snd g f) :=
  isEtale_of_isPullback B S hS _ _ _ _ (AlgebraicSpaces.isPullback_fiberProduct B S hS
    (F := ⟨Z, hZ⟩) (G := ⟨F, hF⟩) (H := ⟨G, hG⟩) (ObjectProperty.homMk g)
    (ObjectProperty.homMk f)) hg

/-! ### Two lemmas on points -/

variable {B S hS} {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {P : MorphismProperty Scheme.{u}}

/-- `P` holds on every étale chart of `f` if every point of the source is in the image of an étale
morphism `q` such that `P` holds on every étale chart of `q ≫ f`. -/
private theorem holdsOnEveryEtaleChart_of_forall_exists_etale
    (hP : IsEtaleLocalOnSourceAndTarget P) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (h : ∀ x : points B S hS X, ∃ (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (q : F ⟶ X),
      IsAlgebraicSpace B S hS F ∧ IsEtale B S hS q ∧ HoldsOnEveryEtaleChart B S hS P (q ≫ f) ∧
        x ∈ Set.range (pointsMap B S hS F q)) :
    HoldsOnEveryEtaleChart B S hS P f := by
  refine (holdsOnEveryEtaleChart_iff_forall_atPoint B S hS _ hP f).2 fun x d ↦ ?_
  obtain ⟨F, q, hF, hq, hqf, x', rfl⟩ := h x
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hF hY (q ≫ f) x'
  refine (chart_property_iff_of_pointedCharts B S hS _
    (MorphismOfGerms.hasRepresentativeWithProperty_isEtaleLocalOnSourceAndTarget _ hP) f _
    { U := c.U
      V := c.V
      a := c.a ≫ q
      b := c.b
      h := c.h
      a_etale := presheaf_etale_of_isEtale B S hS
        (isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS c.a_etale) hq)
      b_etale := c.b_etale
      comm := by rw [c.comm, Category.assoc]
      representative := c.representative
      point := c.point
      maps_to := by rw [pointsMap_comp_apply, c.maps_to] } d).1
    ((holdsOnEveryEtaleChart_iff_forall_atPoint B S hS _ hP (q ≫ f)).1 hqf x' c)

/-- `P` holds on every étale chart of `f` if every point of the source maps into the image of an
étale morphism `v` such that `P` holds on every étale chart of a base change of `f` along `v`. -/
private theorem holdsOnEveryEtaleChart_of_forall_exists_isPullback [P.IsStableUnderComposition]
    (hP : IsEtaleLocalOnSourceAndTarget P)
    (hPe : ∀ {T W : Scheme.{u}} (g : T ⟶ W), Etale g → P g)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (h : ∀ x : points B S hS X, ∃ (V W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (v : V ⟶ Y)
      (q : W ⟶ X) (p : W ⟶ V), IsAlgebraicSpace B S hS V ∧ IsEtale B S hS v ∧
        IsPullback p q v f ∧ HoldsOnEveryEtaleChart B S hS P p ∧
        pointsMap B S hS X f x ∈ Set.range (pointsMap B S hS V v)) :
    HoldsOnEveryEtaleChart B S hS P f := by
  refine holdsOnEveryEtaleChart_of_forall_exists_etale hP hY fun x ↦ ?_
  obtain ⟨V, W, v, q, p, hV, hv, sq, hs, y, hy⟩ := h x
  have hW : IsAlgebraicSpace B S hS W :=
    (isAlgebraicSpace_pullback B S hS v f hV hX hY).of_iso sq.isoPullback.symm
  obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS sq y x hy
  refine ⟨W, q, hW, ?_, ?_, w, hw⟩
  · rw [← sq.isoPullback_hom_snd]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS _)
      (isEtale_pullback_snd B S hS hX hY hV v f hv)
  · rw [← sq.w]
    exact holdsOnEveryEtaleChart_comp B S hS P hP hW hV hY p v hs
      (holdsOnEveryEtaleChart_of_isEtale_hom B S hS P hPe hY hv)

/-! ### The criteria -/

/-- `P` holds on every étale chart of a base change of `f` if it holds on every étale chart of
`f`. -/
private theorem holdsOnEveryEtaleChart_pullback_snd [P.IsStableUnderBaseChange]
    (hP : IsEtaleLocalOnSourceAndTarget P) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) {f : X ⟶ Y}
    (hf : HoldsOnEveryEtaleChart B S hS P f) (g : Z ⟶ Y) :
    HoldsOnEveryEtaleChart B S hS P (pullback.snd f g) :=
  (holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS P hP).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS
      (F := ⟨X, hX⟩) (G := ⟨Z, hZ⟩) (H := ⟨Y, hY⟩) (ObjectProperty.homMk f)
      (ObjectProperty.homMk g)) hf

/-- `P` holds on every étale chart of one projection of `X ×_Y Z` onto `Z` exactly when it holds on
every étale chart of the other. -/
theorem holdsOnEveryEtaleChart_pullback_fst_iff_snd (g : Z ⟶ Y) (f : X ⟶ Y) :
    HoldsOnEveryEtaleChart B S hS P (pullback.fst g f) ↔
      HoldsOnEveryEtaleChart B S hS P (pullback.snd f g) :=
  ⟨fun h ↦ pullbackSymmetry_hom_comp_fst f g ▸ (holdsOnEveryEtaleChart_iso_comp_iff ..).2 h,
    fun h ↦ pullbackSymmetry_hom_comp_snd g f ▸ (holdsOnEveryEtaleChart_iso_comp_iff ..).2 h⟩

variable (B S hS P) in
/-- `P` holds on every étale chart of `f` if it holds on every étale chart of every base change of
`f` to an affine scheme. -/
theorem holdsOnEveryEtaleChart_of_affine_baseChange
    (hP : IsEtaleLocalOnSourceAndTarget P) (hPcomp : P.IsStableUnderComposition)
    (hPetale : ∀ {T W : Scheme.{u}} (g : T ⟶ W), Etale g → P g)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
        HoldsOnEveryEtaleChart B S hS P (pullback.fst g f)) :
    HoldsOnEveryEtaleChart B S hS P f :=
  holdsOnEveryEtaleChart_of_forall_exists_isPullback hP hPetale hX hY fun x ↦ by
    obtain ⟨T, g, hT, hg, hz⟩ :=
      exists_affine_etale_chart_at_point B S hS Y hY (pointsMap B S hS X f x)
    exact ⟨_, _, g, _, _, isAlgebraicSpace_yoneda B S hS T, isEtale_of_presheaf_etale B S hS hg,
      .of_hasPullback g f, hf T g hT, hz⟩

/-- `P` holds on every étale chart of `f` exactly when it holds on Zariski coverings of the target
and the source. -/
private theorem holdsOnEveryEtaleChart_iff_exists_isZariskiCover [P.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] (hP : IsEtaleLocalOnSourceAndTarget P)
    (hPe : ∀ {T W : Scheme.{u}} (g : T ⟶ W), Etale g → P g)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    HoldsOnEveryEtaleChart B S hS P f ↔
      ∃ (I : Type u) (V : I → Subfunctor Y) (J : I → Type u)
        (U : ∀ i, J i → Subfunctor (pullback f (V i).ι)),
        IsZariskiCover B S hS I V ∧ (∀ i, IsZariskiCover B S hS (J i) (U i)) ∧
          ∀ i j, HoldsOnEveryEtaleChart B S hS P ((U i j).ι ≫ pullback.snd f (V i).ι) := by
  have key {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F) {J : Type u}
      {U : J → Subfunctor F} (hU : IsZariskiCover B S hS J U) (x : points B S hS F) :
      ∃ j, x ∈ Set.range (pointsMap B S hS (U j).toFunctor (U j).ι) :=
    Set.mem_iUnion.1 (((isZariskiCover_iff_iUnion_points B S hS F hF J U hU.1).1 hU).symm ▸
      Set.mem_univ x)
  refine ⟨fun hf ↦ ?_, fun ⟨I, V, J, U, hV, hU, hs⟩ ↦ ?_⟩
  · have hV := (isOpenSubspace_top hY).1
    have hW := isAlgebraicSpace_pullback B S hS f (⊤ : Subfunctor Y).ι hX hV hY
    exact ⟨PUnit, fun _ ↦ ⊤, fun _ ↦ PUnit, fun _ _ ↦ ⊤, isZariskiCover_top hY,
      fun _ ↦ isZariskiCover_top hW, fun _ _ ↦ (holdsOnEveryEtaleChart_iso_comp_iff ..).2
        (holdsOnEveryEtaleChart_pullback_snd hP hX hY hV hf _)⟩
  · refine holdsOnEveryEtaleChart_of_forall_exists_isPullback hP hPe hX hY fun x ↦ ?_
    obtain ⟨i, hi⟩ := key hY hV (pointsMap B S hS X f x)
    refine ⟨_, _, (V i).ι, _, _, (hV.1 i).1, isEtale_ι_of_isOpenSubspace (hV.1 i),
      (IsPullback.of_hasPullback f (V i).ι).flip,
      holdsOnEveryEtaleChart_of_forall_exists_etale hP (hV.1 i).1 fun w ↦ ?_, hi⟩
    obtain ⟨j, hj⟩ := key (isAlgebraicSpace_pullback B S hS f (V i).ι hX (hV.1 i).1 hY) (hU i) w
    exact ⟨_, (U i j).ι, ((hU i).1 j).1, isEtale_ι_of_isOpenSubspace ((hU i).1 j), hs i j, hj⟩

/-- `P` holds on every étale chart of `f` exactly when it holds on some surjective étale chart. -/
private theorem holdsOnEveryEtaleChart_iff_exists_isSurjective
    (hP : IsEtaleLocalOnSourceAndTarget P) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    HoldsOnEveryEtaleChart B S hS P f ↔
      ∃ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (a : U ⟶ V),
        IsEtale B S hS p ∧ IsEtale B S hS q ∧ IsSurjective B S hS p ∧
          p ≫ f = yoneda.map a ≫ q ∧ HoldsOnEveryEtaleChart B S hS P (yoneda.map a) := by
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP hX hY f).trans ?_
  refine exists₅_congr fun U V p q a ↦ ?_
  exact and_congr (isEtale_iff_presheaf_of_yoneda B S hS p).symm
    (and_congr (isEtale_iff_presheaf_of_yoneda B S hS q).symm
      (and_congr (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U p)
        (and_congr eq_comm (holdsOnEveryEtaleChart_yoneda_map_iff B S hS hP a).symm)))

variable (B S hS P) in
/-- Equivalent conditions on a morphism `f : X ⟶ Y` of algebraic spaces: `P` holds on every étale
chart of `f`; every point of `X` has an open neighbourhood on which this is true; it is true for the
base change along every morphism from a scheme, or from an affine scheme, or along some surjective
étale chart of `Y`; it is true for the composite with some surjective étale chart of `X`; it is true
for every square of étale charts, or for one which is surjective onto `X`; it is true on Zariski
coverings of the target and the source. -/
theorem holdsOnEveryEtaleChart_tfae
    (hP : IsEtaleLocalOnSourceAndTarget P) (hPcomp : P.IsStableUnderComposition)
    (hPbc : P.IsStableUnderBaseChange)
    (hPetale : ∀ {Z W : Scheme.{u}} (g : Z ⟶ W), AlgebraicGeometry.Etale g → P g)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE [
      HoldsOnEveryEtaleChart B S hS P f,
      ∀ x : points B S hS X, ∃ U : Subfunctor X, IsOpenSubspace B S hS U ∧
        ∃ x' : points B S hS U.toFunctor,
          pointsMap B S hS U.toFunctor U.ι x' = x ∧
            HoldsOnEveryEtaleChart B S hS P (U.ι ≫ f),
      ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        HoldsOnEveryEtaleChart B S hS P (pullback.fst g f),
      ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          HoldsOnEveryEtaleChart B S hS P (pullback.fst g f),
      ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        IsSurjective B S hS g ∧ IsEtale B S hS g ∧
          HoldsOnEveryEtaleChart B S hS P (pullback.fst g f),
      ∃ (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X),
        IsSurjective B S hS p ∧ IsEtale B S hS p ∧
          HoldsOnEveryEtaleChart B S hS P (p ≫ f),
      ∀ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (a : U ⟶ V),
        IsEtale B S hS p → IsEtale B S hS q → p ≫ f = yoneda.map a ≫ q →
          HoldsOnEveryEtaleChart B S hS P (yoneda.map a),
      ∃ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X) (q : yoneda.obj V ⟶ Y) (a : U ⟶ V),
        IsEtale B S hS p ∧ IsEtale B S hS q ∧ IsSurjective B S hS p ∧
          p ≫ f = yoneda.map a ≫ q ∧ HoldsOnEveryEtaleChart B S hS P (yoneda.map a),
      ∃ (I : Type u) (Yopen : I → Subfunctor Y) (J : I → Type u)
        (Xopen : ∀ i, J i → Subfunctor (pullback f (Yopen i).ι)),
        IsZariskiCover B S hS I Yopen ∧ (∀ i, IsZariskiCover B S hS (J i) (Xopen i)) ∧
          ∀ i j, HoldsOnEveryEtaleChart B S hS P
            ((Xopen i j).ι ≫ pullback.snd f (Yopen i).ι)
    ] := by
  have hyo := isAlgebraicSpace_yoneda B S hS
  tfae_have 1 → 2 := fun hf x ↦ by
    obtain ⟨x', hx'⟩ := pointsMap_surjective_of_isIso B S hS (⊤ : Subfunctor X).ι x
    exact ⟨⊤, isOpenSubspace_top hX, x', hx', (holdsOnEveryEtaleChart_iso_comp_iff ..).2 hf⟩
  tfae_have 2 → 1 := fun h ↦ holdsOnEveryEtaleChart_of_forall_exists_etale hP hY fun x ↦
    let ⟨U, hU, x', hx', hs⟩ := h x
    ⟨_, U.ι, hU.1, isEtale_ι_of_isOpenSubspace hU, hs, x', hx'⟩
  tfae_have 1 → 3 := fun hf Z g ↦ (holdsOnEveryEtaleChart_pullback_fst_iff_snd g f).2
    (holdsOnEveryEtaleChart_pullback_snd hP hX hY (hyo Z) hf g)
  tfae_have 3 → 4 := fun h Z g _ ↦ h Z g
  tfae_have 4 → 1 := holdsOnEveryEtaleChart_of_affine_baseChange B S hS P hP hPcomp hPetale hX hY f
  tfae_have 3 → 5 := fun h ↦ by
    obtain ⟨V, g, hs, hg⟩ := hY.exists_atlas
    exact ⟨V, g, (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V g).1 hs,
      isEtale_of_presheaf_etale B S hS hg, h V g⟩
  tfae_have 5 → 1 := fun ⟨V, g, hs, hg, h⟩ ↦
    holdsOnEveryEtaleChart_of_forall_exists_isPullback hP hPetale hX hY fun x ↦
      ⟨_, _, g, _, _, hyo V, hg, .of_hasPullback g f, h, hs _⟩
  tfae_have 6 → 1 := fun ⟨U, p, hs, hp, h⟩ ↦
    holdsOnEveryEtaleChart_of_forall_exists_etale hP hY fun x ↦ ⟨_, p, hyo U, hp, h, hs x⟩
  tfae_have 1 ↔ 7 := by
    simp only [isEtale_iff_presheaf_of_yoneda, holdsOnEveryEtaleChart_yoneda_map_iff B S hS hP]
    exact forall₅_congr fun _ _ _ _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_left eq_comm
  tfae_have 1 ↔ 8 := holdsOnEveryEtaleChart_iff_exists_isSurjective hP hX hY f
  tfae_have 8 → 6 := fun ⟨U, V, p, q, a, hp, hq, hs, hc, h⟩ ↦ ⟨U, p, hs, hp, hc ▸
    holdsOnEveryEtaleChart_comp B S hS P hP (hyo U) (hyo V) hY _ q h
      (holdsOnEveryEtaleChart_of_isEtale_hom B S hS P hPetale hY hq)⟩
  tfae_have 1 ↔ 9 := holdsOnEveryEtaleChart_iff_exists_isZariskiCover hP hPetale hX hY f
  tfae_finish

end AlgebraicGeometry.Space

end
