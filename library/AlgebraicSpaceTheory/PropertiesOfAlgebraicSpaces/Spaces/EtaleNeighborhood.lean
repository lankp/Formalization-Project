/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite

/-!
# Étale neighbourhoods of a geometric point of an algebraic space

An étale neighbourhood of a geometric point `x` of an algebraic space `F` over `S` is an algebraic
space étale over `F` with a lift of `x`.  A small étale neighbourhood is one whose space is a
scheme.

## Main definitions

* `AlgebraicGeometry.Space.EtaleNeighborhood.ofSmallEtale`: the functor from the small étale
  neighbourhoods to all étale neighbourhoods.
* `AlgebraicGeometry.Space.etaleSiteObjectOfNeighborhood`,
  `AlgebraicGeometry.Space.etaleNeighborhoodOfSitePoint`: the passage between étale neighbourhoods
  and objects of the spaces-étale site with a lift of `x`.

## Main results

* `AlgebraicGeometry.Space.EtaleNeighborhood.instIsCofiltered`: the category of étale neighbourhoods
  is cofiltered.
* `AlgebraicGeometry.Space.EtaleNeighborhood.exists_smallEtaleNeighborhood_refinement`: every étale
  neighbourhood is refined by a small one, so that `ofSmallEtale` is initial.
* `AlgebraicGeometry.Space.exists_lift_to_etaleCovering`: a geometric point of the target of a
  covering lifts to a member of the covering.

## References

* [Stacks Project, Tag 04JV](https://stacks.math.columbia.edu/tag/04JV)
* [Stacks Project, Tag 04JW](https://stacks.math.columbia.edu/tag/04JW)
* [Stacks Project, Tag 04JX](https://stacks.math.columbia.edu/tag/04JX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace EtaleNeighborhood

variable {B S hS F}
variable {hF : IsAlgebraicSpace B S hS F} {x : GeometricPoint B S hS F}

/-- The algebraic space `F` as an étale neighbourhood of a geometric point of `F`. -/
def self (hF : IsAlgebraicSpace B S hS F) (x : GeometricPoint B S hS F) :
    EtaleNeighborhood B S hS F hF x where
  space := F
  isAlgebraicSpace := hF
  toBase := 𝟙 F
  etale_toBase := isEtale_of_isIso B S hS (𝟙 F)
  point := x.val.value
  point_comp := by simp

/-- A geometric point has an étale neighbourhood. -/
instance : Inhabited (EtaleNeighborhood B S hS F hF x) := ⟨self hF x⟩

/-- A geometric point has an étale neighbourhood. -/
instance : Nonempty (EtaleNeighborhood B S hS F hF x) := ⟨self hF x⟩

/-! ### Small étale neighbourhoods -/

/-- The functor from the small étale neighbourhoods of a geometric point to its étale
neighbourhoods. -/
noncomputable def ofSmallEtale (hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) :
    SmallEtaleNeighborhood x ⥤ EtaleNeighborhood B S hS F hF x where
  obj U :=
    { space := yoneda.obj U.chart.obj.left
      isAlgebraicSpace := isAlgebraicSpace_yoneda B S hS _
      toBase := U.chart.obj.hom
      etale_toBase := isEtale_of_presheaf_etale B S hS U.chart.property
      point := U.point
      point_comp := U.point_comp }
  map {U V} f :=
    { hom := yoneda.map f.hom.hom.left
      over := CostructuredArrow.w f.hom.hom
      point_comp := f.point_comp }
  map_id U := Hom.ext (by simp)
  map_comp f g := Hom.ext (by simp)

/-- The space of `ofSmallEtale U` is the presheaf represented by the chart. -/
@[simp]
theorem ofSmallEtale_obj_space (U : SmallEtaleNeighborhood x) :
    ((ofSmallEtale hF x).obj U).space = yoneda.obj U.chart.obj.left := rfl

/-- The structure morphism of `ofSmallEtale U` is that of the chart. -/
@[simp]
theorem ofSmallEtale_obj_toBase (U : SmallEtaleNeighborhood x) :
    ((ofSmallEtale hF x).obj U).toBase = U.chart.obj.hom := rfl

/-- The lift of the geometric point to `ofSmallEtale U` is the lift to `U`. -/
@[simp]
theorem ofSmallEtale_obj_point (U : SmallEtaleNeighborhood x) :
    ((ofSmallEtale hF x).obj U).point = U.point := rfl

/-- The functor `ofSmallEtale` sends a morphism to its image under the Yoneda embedding. -/
@[simp]
theorem ofSmallEtale_map_hom {U V : SmallEtaleNeighborhood x} (f : U ⟶ V) :
    ((ofSmallEtale hF x).map f).hom = yoneda.map f.hom.hom.left := rfl

/-- The functor `ofSmallEtale` is faithful. -/
instance : (ofSmallEtale hF x).Faithful where
  map_injective {U V} f g h := by
    have h' : yoneda.map f.hom.hom.left = yoneda.map g.hom.hom.left := congrArg Hom.hom h
    exact SmallEtaleNeighborhood.Hom.ext (ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ (yoneda.map_injective h')))

/-- The functor `ofSmallEtale` is full. -/
instance : (ofSmallEtale hF x).Full where
  map_surjective {U V} h := by
    let k : yoneda.obj U.chart.obj.left ⟶ yoneda.obj V.chart.obj.left := h.hom
    have hk : yoneda.map (yoneda.preimage k) = k := yoneda.map_preimage k
    have hover : k ≫ V.chart.obj.hom = U.chart.obj.hom := h.over
    have hpoint : k.app (Opposite.op x.val.siteObject) U.point = V.point := h.point_comp
    refine ⟨⟨ObjectProperty.homMk (CostructuredArrow.homMk (yoneda.preimage k) ?_), ?_⟩, ?_⟩
    · rwa [hk]
    · change U.point ≫ yoneda.preimage k = V.point
      exact (congrArg (fun k' ↦ k'.app (Opposite.op x.val.siteObject) U.point) hk).trans hpoint
    · exact Hom.ext hk

/-! ### Refinements -/

/-- Two sections with the same image come from a section of the fibre product. -/
private theorem exists_app_eq_of_isPullback {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y} (sq : IsPullback p q f g)
    {T : (BigFppfOver B S hS)ᵒᵖ} (a : X.obj T) (b : Z.obj T) (h : f.app T a = g.app T b) :
    ∃ w : W.obj T, p.app T w = a ∧ q.app T w = b :=
  Types.exists_of_isPullback (sq.map ((evaluation _ _).obj T)) a b h

/-- The base change of an étale morphism of algebraic spaces is étale. -/
private theorem isEtale_pullback_snd {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hZ : IsAlgebraicSpace B S hS Z)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : IsEtale B S hS f) (g : Z ⟶ Y) :
    IsEtale B S hS (pullback.snd f g) :=
  isEtale_of_isPullback B S hS _ _ _ _ (AlgebraicSpaces.isPullback_fiberProduct B S hS
    (F := ⟨X, hX⟩) (G := ⟨Z, hZ⟩) (H := ⟨Y, hY⟩) (ObjectProperty.homMk f)
    (ObjectProperty.homMk g)) hf

/-- Two étale neighbourhoods of a geometric point have a common refinement. -/
@[stacks 04JW "common_refinement"]
theorem exists_common_refinement (U V : EtaleNeighborhood B S hS F hF x) :
    ∃ W : EtaleNeighborhood B S hS F hF x, Nonempty ((W ⟶ U) × (W ⟶ V)) := by
  obtain ⟨w, hwU, hwV⟩ := exists_app_eq_of_isPullback (IsPullback.of_hasPullback U.toBase V.toBase)
    U.point V.point (U.point_comp.trans V.point_comp.symm)
  let W : EtaleNeighborhood B S hS F hF x :=
    { space := pullback U.toBase V.toBase
      isAlgebraicSpace :=
        isAlgebraicSpace_pullback B S hS _ _ U.isAlgebraicSpace V.isAlgebraicSpace hF
      toBase := pullback.snd U.toBase V.toBase ≫ V.toBase
      etale_toBase := isEtale_comp B S hS (isEtale_pullback_snd U.isAlgebraicSpace
        V.isAlgebraicSpace hF U.etale_toBase _) V.etale_toBase
      point := w
      point_comp := (congrArg (V.toBase.app _) hwV).trans V.point_comp }
  exact ⟨W, ⟨⟨pullback.fst U.toBase V.toBase, pullback.condition, hwU⟩,
    ⟨pullback.snd U.toBase V.toBase, rfl, hwV⟩⟩⟩

/-- Two morphisms to `Y` over `Z` are equal on the preimage of the diagonal of `Y` over `Z`. -/
private theorem snd_comp_eq_of_diagonal {C : Type*} [Category* C] [HasPullbacks C] {X Y Z : C}
    (f : Y ⟶ Z) (a b : X ⟶ Y) (h : a ≫ f = b ≫ f) :
    pullback.snd (pullback.diagonal f) (pullback.lift a b h) ≫ a =
      pullback.snd (pullback.diagonal f) (pullback.lift a b h) ≫ b := by
  have hc := pullback.condition (f := pullback.diagonal f) (g := pullback.lift a b h)
  have h₁ := congrArg (· ≫ pullback.fst f f) hc
  have h₂ := congrArg (· ≫ pullback.snd f f) hc
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
    pullback.diagonal_snd, Category.comp_id] at h₁ h₂
  exact h₁.symm.trans h₂

/-- The points of `V ×_F V` given by the lifts of `x` to `V` and to `U` agree, for two morphisms
`h₁ h₂ : U ⟶ V` of étale neighbourhoods of `x`. -/
private theorem diagonal_app_point_eq_lift_app_point {U V : EtaleNeighborhood B S hS F hF x}
    (h₁ h₂ : U ⟶ V) :
    (pullback.diagonal V.toBase).app _ V.point =
      (pullback.lift h₁.hom h₂.hom (h₁.over.trans h₂.over.symm)).app _ U.point := by
  refine Types.ext_of_isPullback ((IsPullback.of_hasPullback V.toBase V.toBase).map
    ((evaluation _ _).obj (Opposite.op x.val.siteObject))) ?_ ?_
  · refine (congrArg (fun k : V.space ⟶ V.space ↦
      k.app (Opposite.op x.val.siteObject) V.point) (pullback.lift_fst _ _ _)).trans (Eq.symm ?_)
    exact (congrArg (fun k : U.space ⟶ V.space ↦
      k.app (Opposite.op x.val.siteObject) U.point) (pullback.lift_fst _ _ _)).trans h₁.point_comp
  · refine (congrArg (fun k : V.space ⟶ V.space ↦
      k.app (Opposite.op x.val.siteObject) V.point) (pullback.lift_snd _ _ _)).trans (Eq.symm ?_)
    exact (congrArg (fun k : U.space ⟶ V.space ↦
      k.app (Opposite.op x.val.siteObject) U.point) (pullback.lift_snd _ _ _)).trans h₂.point_comp

/-- Two morphisms `h₁ h₂ : U ⟶ V` of étale neighbourhoods of a geometric point become equal on a
refinement of `U`. -/
@[stacks 04JW "equalizing_refinement"]
theorem exists_equalizing_refinement {U V : EtaleNeighborhood B S hS F hF x} (h₁ h₂ : U ⟶ V) :
    ∃ (W : EtaleNeighborhood B S hS F hF x) (h : W ⟶ U), h ≫ h₁ = h ≫ h₂ := by
  let m : U.space ⟶ pullback V.toBase V.toBase :=
    pullback.lift h₁.hom h₂.hom (h₁.over.trans h₂.over.symm)
  let δ : V.space ⟶ pullback V.toBase V.toBase := pullback.diagonal V.toBase
  have hT := isAlgebraicSpace_pullback B S hS V.toBase V.toBase V.isAlgebraicSpace
    V.isAlgebraicSpace hF
  have hδ : IsEtale B S hS δ := isEtale_of_isEtale_over B S hS V.isAlgebraicSpace hT
    V.isAlgebraicSpace δ (𝟙 _) (pullback.snd V.toBase V.toBase) (isEtale_of_isIso B S hS _)
    (isEtale_pullback_snd V.isAlgebraicSpace V.isAlgebraicSpace hF V.etale_toBase _)
    (pullback.lift_snd _ _ _)
  have hpoint : δ.app _ V.point = m.app _ U.point := diagonal_app_point_eq_lift_app_point h₁ h₂
  obtain ⟨w, -, hw⟩ := exists_app_eq_of_isPullback (IsPullback.of_hasPullback δ m) _ _ hpoint
  let W : EtaleNeighborhood B S hS F hF x :=
    { space := pullback δ m
      isAlgebraicSpace := isAlgebraicSpace_pullback B S hS δ m V.isAlgebraicSpace
        U.isAlgebraicSpace hT
      toBase := pullback.snd δ m ≫ U.toBase
      etale_toBase := isEtale_comp B S hS (isEtale_pullback_snd V.isAlgebraicSpace
        U.isAlgebraicSpace hT hδ m) U.etale_toBase
      point := w
      point_comp := (congrArg (U.toBase.app _) hw).trans U.point_comp }
  refine ⟨W, ⟨pullback.snd δ m, rfl, hw⟩, Hom.ext ?_⟩
  exact snd_comp_eq_of_diagonal V.toBase h₁.hom h₂.hom _

/-- The geometric point of an étale neighbourhood of `x` given by the lift of `x`. -/
def geometricPoint (U : EtaleNeighborhood B S hS F hF x) : GeometricPoint B S hS U.space :=
  ⟨⟨x.val.carrier, x.val.contained, x.val.toBase, U.point⟩, x.property⟩

/-- Every étale neighbourhood of a geometric point is refined by a small one. -/
@[stacks 04JW "scheme_refinement, in the small étale site"]
theorem exists_smallEtaleNeighborhood_refinement (U : EtaleNeighborhood B S hS F hF x) :
    ∃ V : SmallEtaleNeighborhood x, Nonempty ((ofSmallEtale hF x).obj V ⟶ U) := by
  obtain ⟨V, a, hsurj, hetale⟩ := U.isAlgebraicSpace.exists_atlas
  obtain ⟨t, ht⟩ :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS _ U.isAlgebraicSpace V a).1 hsurj
    U.geometricPoint.image
  obtain ⟨s, hs, -⟩ := exists_lift_to_chart hetale U.geometricPoint t ht
  exact ⟨⟨⟨CostructuredArrow.mk (a ≫ U.toBase), U.etale_toBase V a hetale⟩, s,
    (congrArg (U.toBase.app _) hs).trans U.point_comp⟩, ⟨a, rfl, hs⟩⟩

/-- The category of étale neighbourhoods of a geometric point is cofiltered. -/
instance instIsCofiltered : IsCofiltered (EtaleNeighborhood B S hS F hF x) where
  cone_objs U V := by
    obtain ⟨W, ⟨f, g⟩⟩ := exists_common_refinement U V
    exact ⟨W, f, g, trivial⟩
  cone_maps _ _ h₁ h₂ := exists_equalizing_refinement h₁ h₂
  nonempty := ⟨self hF x⟩

/-- The functor `ofSmallEtale` is initial. -/
instance instInitialOfSmallEtale : (ofSmallEtale hF x).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _
    exists_smallEtaleNeighborhood_refinement

end EtaleNeighborhood

/-! ### Coverings of an étale neighbourhood -/

/-- The object of the spaces-étale site of `X` given by an étale neighbourhood of a geometric point
of `X`. -/
def etaleSiteObjectOfNeighborhood (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (U : EtaleNeighborhood B S hS X.1 X.2 x) :
    SpacesEtale B S hS X :=
  ⟨Over.mk (ObjectProperty.homMk U.toBase :
    (⟨U.space, U.isAlgebraicSpace⟩ : AlgebraicSpaces B S hS) ⟶ X),
    U.etale_toBase⟩

/-- The étale neighbourhood of a geometric point `x` of `X` given by an object of the spaces-étale
site of `X` with a lift of `x`. -/
def etaleNeighborhoodOfSitePoint (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (V : SpacesEtale B S hS X)
    (v : ((SpacesEtale.toSpaces B S hS X).obj V).1.obj (Opposite.op x.val.siteObject))
    (hv : (((SpacesEtale.inclusion B S hS X).obj V).hom.hom).app
      (Opposite.op x.val.siteObject) v = x.val.value) :
    EtaleNeighborhood B S hS X.1 X.2 x where
  space := ((SpacesEtale.toSpaces B S hS X).obj V).1
  isAlgebraicSpace := ((SpacesEtale.toSpaces B S hS X).obj V).2
  toBase := (((SpacesEtale.inclusion B S hS X).obj V).hom).hom
  etale_toBase := V.property
  point := v
  point_comp := hv

/-- Let `U` be an étale neighbourhood of a geometric point `x` of an algebraic space `X`.  Every
covering of `U` in the spaces-étale site of `X` has a member to which `x` lifts, so that the
morphism to `U` is a morphism of étale neighbourhoods. -/
@[stacks 04JX]
theorem exists_lift_to_etaleCovering (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (U : EtaleNeighborhood B S hS X.1 X.2 x)
    (E : PreZeroHypercover.{u + 1} (etaleSiteObjectOfNeighborhood B S hS X x U))
    (hE : SpacesEtale.IsCovering B S hS X
      ⟨etaleSiteObjectOfNeighborhood B S hS X x U, E⟩) :
    ∃ i : E.I₀,
      ∃ uiBar : ((SpacesEtale.toSpaces B S hS X).obj (E.X i)).1.obj
        (Opposite.op x.val.siteObject),
      ∃ huiBar : (((SpacesEtale.inclusion B S hS X).obj (E.X i)).hom.hom).app
          (Opposite.op x.val.siteObject) uiBar = x.val.value,
      ∃ φ : etaleNeighborhoodOfSitePoint B S hS X x (E.X i) uiBar huiBar ⟶ U,
        EtaleNeighborhood.Hom.hom φ =
          ((SpacesEtale.toSpaces B S hS X).map (E.f i)).hom := by
  obtain ⟨i, y, hy⟩ := hE U.geometricPoint.image
  let f := ((SpacesEtale.toSpaces B S hS X).map (E.f i)).hom
  have hfg : f ≫ U.toBase = ((SpacesEtale.inclusion B S hS X).obj (E.X i)).hom.hom :=
    congrArg (fun g ↦ g.hom) (E.f i).hom.w
  have hf : IsEtale B S hS f :=
    isEtale_of_isEtale_over B S hS (E.X i).obj.left.property U.isAlgebraicSpace X.property
      f _ U.toBase (E.X i).property U.etale_toBase hfg
  obtain ⟨s, hs, -⟩ := exists_section_lift_of_isEtale (E.X i).obj.left.property hf
    U.geometricPoint y hy
  refine ⟨i, s, ?_, ⟨f, hfg, hs⟩, rfl⟩
  rw [← hfg]
  exact (congrArg (U.toBase.app _) hs).trans U.point_comp

end AlgebraicGeometry.Space

end
