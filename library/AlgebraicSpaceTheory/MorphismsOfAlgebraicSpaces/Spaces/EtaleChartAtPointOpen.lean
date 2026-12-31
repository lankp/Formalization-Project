/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartAtPointOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Stability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleImageSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import SchemeTheory.Descent.Germ.EtaleLocalCriterion

/-!
# Étale-local properties at a point and on an open neighbourhood

Let `P` be a property of morphisms of schemes which is étale local on the source and target. A
morphism of algebraic spaces has the property of germs induced by `P` at a point exactly when `P`
holds on every étale chart over an open neighbourhood of the point.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_iff_exists_open`: the criterion at a point.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_forall_atPoint`: `P` holds on every étale
  chart exactly when the induced property holds at every point.

## References

* [Stacks Project, Tag 04RF](https://stacks.math.columbia.edu/tag/04RF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open subschemes as objects of the site -/

/-- The structure morphism of `openSiteObject B S hS U W` is the inclusion of `W` followed by the
structure morphism of `U`. -/
theorem hom_openSiteObject
    (U : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens) :
    (openSiteObject B S hS U W).hom.hom = W.ι ≫ U.hom.hom := rfl

/-- A morphism to `openSiteObject B S hS U W` followed by the inclusion has its image in `W`. -/
theorem range_map_comp_openSiteObjectHom
    {T U : BigFppfOver B S hS}
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (g : T ⟶ openSiteObject B S hS U W) :
    Set.range ((BigFppfOver.toScheme B S hS).map
        (g ≫ openSiteObjectHom B S hS U W)) ⊆
      (W : Set ((BigFppfOver.toScheme B S hS).obj U)) := by
  rw [Functor.map_comp, map_openSiteObjectHom]
  rintro _ ⟨x, rfl⟩
  exact (show W.toScheme from (BigFppfOver.toScheme B S hS).map g x).property

/-- The restriction of an étale chart to an open subscheme is an étale chart. -/
theorem presheaf_etale_openSiteObjectHom_comp (U : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : yoneda.obj U ⟶ X)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
        (yoneda.map (openSiteObjectHom B S hS U W) ≫ a) :=
  etale_comp_of_scheme B S hS _ a (by
    rw [map_openSiteObjectHom]
    exact inferInstanceAs (Etale W.ι)) ha

/-- A point of the presheaf represented by `U` whose image in the scheme lies in `W` is the image of
a point of `W`. -/
private theorem mem_range_pointsMap_openSiteObjectHom (U : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj U).Opens) (w : points B S hS (yoneda.obj U))
    (hw : pointsToScheme B S hS U w ∈ W) :
    w ∈ Set.range (pointsMap B S hS (yoneda.obj (openSiteObject B S hS U W))
      (yoneda.map (openSiteObjectHom B S hS U W))) :=
  exists_pointsMap_yonedaMap_eq_of_mem_range B S hS _ w ⟨⟨_, hw⟩, rfl⟩

/-! ### Open subspaces and étale charts -/

/-- An étale chart which factors through a monomorphism is an étale chart of the subobject. -/
private theorem etale_of_comp_mono {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (i : Z ⟶ X) [Mono i]
    {V : BigFppfOver B S hS} {a : yoneda.obj V ⟶ X} {a' : yoneda.obj V ⟶ Z} (h : a' ≫ i = a)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a' :=
  have hpb : IsPullback (𝟙 (yoneda.obj V)) a' a i :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [h, Category.id_comp]⟩
  presheaf_of_isPullback B S hS hpb ha

/-- The image of an étale chart is an open subspace, and the chart is a surjective étale chart of
it. -/
private theorem exists_isOpenSubspace_range_eq {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {V : BigFppfOver B S hS} (a : yoneda.obj V ⟶ X)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    ∃ Z : Subfunctor X, IsOpenSubspace B S hS Z ∧
      Set.range (pointsMap B S hS Z.toFunctor Z.ι) = Set.range (pointsMap B S hS _ a) ∧
      ∃ a' : yoneda.obj V ⟶ Z.toFunctor, a' ≫ Z.ι = a ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a' ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a' := by
  let := pointTopology B S hS X
  let := pointTopology B S hS (yoneda.obj V)
  let Z := openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS _ a))
  have hZ : IsOpenSubspace B S hS Z := isOpenSubspace_openSubspaceOfPoints B S hS hX _
    (isOpenMap_pointsMap_of_presheafEtale B S hS a ha).isOpen_range
  have himage := range_pointsMap_ι_openSubspaceOfPoints B S hS (Set.range (pointsMap B S hS _ a))
  have hfac := factorThroughEtaleImage_comp B S hS hX V a Z hZ himage
  exact ⟨Z, hZ, himage, _, hfac, etale_of_comp_mono B S hS Z.ι hfac ha,
    surjective_factor_through_etaleImage (B := B) (S := S) (hS := hS) (U := V) (f := a) (X' := Z)
      (hX' := hZ) (hX'image := himage) _ hfac⟩

/-- If a point of a chart maps to an open subspace `Z`, then the chart maps an open neighbourhood of
the point to `Z`. -/
private theorem exists_open_chart_factorization {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (Z : Subfunctor X) (hZ : IsOpenSubspace B S hS Z) (w : points B S hS (yoneda.obj U))
    (hw : pointsMap B S hS (yoneda.obj U) a w ∈ Set.range (pointsMap B S hS Z.toFunctor Z.ι)) :
    ∃ W : ((BigFppfOver.toScheme B S hS).obj U).Opens, pointsToScheme B S hS U w ∈ W ∧
      ∃ a' : yoneda.obj (openSiteObject B S hS U W) ⟶ Z.toFunctor,
        a' ≫ Z.ι = yoneda.map (openSiteObjectHom B S hS U W) ≫ a := by
  let := pointTopology B S hS X
  let := pointTopology B S hS (yoneda.obj U)
  let s := pointsMap B S hS (yoneda.obj U) a ⁻¹' Set.range (pointsMap B S hS Z.toFunctor Z.ι)
  have hs : IsOpen s := (continuous_pointsMap B S hS a).isOpen_preimage _
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS Z.ι hZ.2)
  let W : ((BigFppfOver.toScheme B S hS).obj U).Opens :=
    ⟨pointsToScheme B S hS U '' s, (isOpen_pointTopology_yoneda_iff_isOpen_image B S hS U s).1 hs⟩
  refine ⟨W, ⟨w, hw, rfl⟩, (factorsThrough_openSubspace_iff_points B S hS hX
    (isAlgebraicSpace_yoneda B S hS _) Z hZ _).2 ?_⟩
  rintro _ ⟨v, rfl⟩
  have hv : pointsToScheme B S hS U (pointsMap B S hS _
      (yoneda.map (openSiteObjectHom B S hS U W)) v) ∈ W := by
    rw [pointsToScheme_pointsMap_yoneda, map_openSiteObjectHom]
    exact (show W.toScheme from pointsToScheme B S hS _ v).2
  obtain ⟨w', hw', h⟩ := hv
  rw [pointsMap_comp_apply, ← injective_pointsToScheme B S hS U h]
  exact hw'

/-! ### The property at a point -/

/-- A property étale local on the source and target holds for the germ of `f` at `x` exactly when it
holds for the restriction of `f` to an open neighbourhood of `x`. -/
private theorem hasRepresentativeWithProperty_ofSchemeHom_iff {P : MorphismProperty Scheme.{u}}
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P) {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) :
    MorphismOfGerms.HasRepresentativeWithProperty P (MorphismOfGerms.ofSchemeHom f x) ↔
      ∃ W : X.Opens, x ∈ W ∧ P (W.ι ≫ f) := by
  constructor
  · rintro ⟨r, hr, hPr⟩
    obtain ⟨W, hxW, hWr, hW, h⟩ := MorphismOfGerms.mk_eq_mk_iff.mp hr
    have h' : X.homOfLE hWr ≫ r.hom = W.ι ≫ f :=
      h.trans (X.homOfLE_ι_assoc hW f)
    exact ⟨W, hxW, h' ▸ hP.precomp.precomp (X.homOfLE hWr) inferInstance r.hom hPr⟩
  · rintro ⟨W, hxW, hPW⟩
    refine ⟨⟨W, hxW, W.ι ≫ f, rfl⟩, MorphismOfGerms.mk_eq_mk_iff.mpr
      ⟨W, hxW, le_rfl, le_top,
        (X.homOfLE_ι_assoc le_rfl f).trans (X.homOfLE_ι_assoc le_top f).symm⟩, hPW⟩

/-- The point of a chart at a point is the image of its field-valued point. -/
private theorem sourcePoint_eq_pointsToScheme {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {x : points B S hS X} (c : EtaleChartAtPoint B S hS f x) :
    c.sourcePoint B S hS =
      pointsToScheme B S hS c.U (c.representative.class B S hS (yoneda.obj c.U)) :=
  congrArg (fun y : Spec (.of c.representative.carrier) ↦
    (BigFppfOver.toScheme B S hS).map c.representative.value y) (Subsingleton.elim _ _)

/-- The restriction of a commutative square of charts along `i` commutes. -/
private theorem yoneda_map_comp_comm
    {U V V' : BigFppfOver B S hS} {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (i : V' ⟶ U) (h : U ⟶ V) (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (f : X ⟶ Y)
    (aZ : yoneda.obj V' ⟶ Z) (ι : Z ⟶ X) (comm : yoneda.map h ≫ b = a ≫ f)
    (hfac : aZ ≫ ι = yoneda.map i ≫ a) :
    yoneda.map (i ≫ h) ≫ b = aZ ≫ ι ≫ f := by
  rw [yoneda.map_comp, Category.assoc, comm, ← Category.assoc, ← hfac, Category.assoc]

add_to_stacks 04RF MorphismOfGerms.hasRepresentativeWithProperty_isEtaleLocalOnSourceAndTarget

/-- **Stacks 04RF, (2).** Let `P` be a property of morphisms of schemes which is étale local on the
source and target. A morphism `f` of algebraic spaces over `S` has the induced property of germs at
`x` exactly when `P` holds on every étale chart of the restriction of `f` to an open subspace
containing `x`. -/
@[stacks 04RF "part (2)"]
theorem holdsOnEveryEtaleChartAtPoint_iff_exists_open
    (P : MorphismProperty Scheme.{u})
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (x : points B S hS X) :
    HoldsOnEveryEtaleChartAtPoint B S hS
      (MorphismOfGerms.HasRepresentativeWithProperty P) f x ↔
      ∃ (U : Subfunctor X), IsOpenSubspace B S hS U ∧
        x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) ∧
          HoldsOnEveryEtaleChart B S hS P (U.ι ≫ f) := by
  constructor
  · intro hAt
    obtain ⟨c, hc⟩ := (holdsOnEveryEtaleChartAtPoint_iff_some B S hS _
      (MorphismOfGerms.hasRepresentativeWithProperty_isEtaleLocalOnSourceAndTarget P hP)
      hX hY f x).1 hAt
    obtain ⟨W, hxW, hPW⟩ := (hasRepresentativeWithProperty_ofSchemeHom_iff hP _ _).1 hc
    obtain ⟨Z, hZ, himage, a, hfac, ha, hsurj⟩ := exists_isOpenSubspace_range_eq B S hS hX _
      (presheaf_etale_openSiteObjectHom_comp B S hS c.U W c.a c.a_etale)
    refine ⟨Z, hZ, ?_, (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP hZ.1 hY _).2
      ⟨_, c.V, a, c.b, openSiteObjectHom B S hS c.U W ≫ c.h, ha, c.b_etale, hsurj,
        yoneda_map_comp_comm B S hS _ c.h c.a c.b f a Z.ι c.comm hfac,
        hPW⟩⟩
    rw [himage, pointsMap_comp, Set.range_comp]
    exact ⟨_, mem_range_pointsMap_openSiteObjectHom B S hS c.U W _
      (sourcePoint_eq_pointsToScheme B S hS c ▸ hxW), c.maps_to⟩
  · rintro ⟨Z, hZ, hxZ, hP'⟩ c
    obtain ⟨W, hW, a, hfac⟩ := exists_open_chart_factorization B S hS hX c.U c.a Z hZ
      (c.representative.class B S hS (yoneda.obj c.U)) (c.maps_to.symm ▸ hxZ)
    have ha := etale_of_comp_mono B S hS Z.ι hfac
      (presheaf_etale_openSiteObjectHom_comp B S hS c.U W c.a c.a_etale)
    exact (hasRepresentativeWithProperty_ofSchemeHom_iff hP _ _).2
      ⟨W, (sourcePoint_eq_pointsToScheme B S hS c).symm ▸ hW,
        hP' _ c.V a c.b _ ha c.b_etale
          (yoneda_map_comp_comm B S hS _ c.h c.a c.b f a Z.ι c.comm hfac)⟩

/-- **Stacks 04RF, (3).** Let `P` be a property of morphisms of schemes which is étale local on the
source and target. It holds on every étale chart of `f` exactly when `f` has the induced property of
germs at every point. -/
@[stacks 04RF "part (3)"]
theorem holdsOnEveryEtaleChart_iff_forall_atPoint
    (P : MorphismProperty Scheme.{u})
    (hP : AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    HoldsOnEveryEtaleChart B S hS P f ↔
      ∀ x : points B S hS X,
        HoldsOnEveryEtaleChartAtPoint B S hS
          (MorphismOfGerms.HasRepresentativeWithProperty P) f x := by
  have hiff {X Y : Scheme.{u}} (g : X ⟶ Y) :=
    AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_forall_hasRepresentativeWithProperty P hP g
  refine ⟨fun h x c ↦ (hiff _).1
    (h c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm) _, fun hAt U V a b h ha hb comm ↦
    (hiff _).2 fun y ↦ ?_⟩
  let p := schemePointRepresentative B S hS U y
  let c : EtaleChartAtPoint B S hS f
      (pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U))) :=
    { U := U
      V := V
      a := a
      b := b
      h := h
      a_etale := ha
      b_etale := hb
      comm := comm
      representative := p
      point := IsLocalRing.closedPoint p.carrier
      maps_to := rfl }
  have hy : c.sourcePoint B S hS = y := schemePointRepresentative_point B S hS U y
  exact hy ▸ hAt _ c

end AlgebraicGeometry.Space

end
