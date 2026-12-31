/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.Descent.Germ.Local
public import SchemeTheory.Descent.Germ.OfSchemeHom

/-!
# Étale-local properties at a point of a morphism of algebraic spaces

Let `Q` be a property of morphisms of germs of schemes that is étale local on source and target. A
morphism of algebraic spaces has `Q` at a point if it has `Q` on every, or equivalently on one,
square of étale charts with a point over the given one.

## Main definitions

* `AlgebraicGeometry.Space.EtaleChartAtPoint`: a square of étale charts with a point over a given
  point.
* `AlgebraicGeometry.Space.HoldsOnEveryEtaleChartAtPoint`,
  `AlgebraicGeometry.Space.HoldsOnSomeEtaleChartAtPoint`: the two conditions.

## Main results

* `AlgebraicGeometry.Space.exists_etaleChartAtPoint`: every point has such a square.
* `AlgebraicGeometry.Space.chart_property_iff_of_pointedCharts`: two such squares give the same
  value of `Q`.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_iff_some`: the two conditions are
  equivalent.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_iff_chartMap`: a morphism has `Q` at a
  point if and only if the morphism of charts has `Q` at the point above it.

## Implementation notes

A point of a presheaf is a class of field-valued points. So a chart at a point contains a
field-valued point of the chart that represents it.

## References

* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 04RE](https://stacks.math.columbia.edu/tag/04RE)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A square of étale charts of `f` with a point of the chart of the source over `x`, given by a
field-valued point. -/
structure EtaleChartAtPoint (f : F ⟶ G) (x : points B S hS F) where
  /-- The source chart. -/
  U : BigFppfOver B S hS
  /-- The target chart. -/
  V : BigFppfOver B S hS
  /-- The morphism from the source chart. -/
  a : yoneda.obj U ⟶ F
  /-- The morphism from the target chart. -/
  b : yoneda.obj V ⟶ G
  /-- The morphism of charts. -/
  h : U ⟶ V
  /-- The source chart is étale. -/
  a_etale :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a
  /-- The target chart is étale. -/
  b_etale :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b
  /-- The square of charts commutes. -/
  comm : yoneda.map h ≫ b = a ≫ f
  /-- A field-valued point of the source chart. -/
  representative : FieldValuedPoint B S hS (yoneda.obj U)
  /-- The point of the spectrum of the field. -/
  point : Spec (.of representative.carrier)
  /-- The field-valued point lies over `x`. -/
  maps_to : pointsMap B S hS (yoneda.obj U) a
    (representative.class B S hS (yoneda.obj U)) = x

/-- The point of the source chart. -/
noncomputable abbrev EtaleChartAtPoint.sourcePoint {f : F ⟶ G} {x : points B S hS F}
    (c : EtaleChartAtPoint B S hS f x) : (BigFppfOver.toScheme B S hS).obj c.U :=
  ((BigFppfOver.toScheme B S hS).map c.representative.value) c.point

/-- **Stacks 04RE.** The morphism `f` has `Q` on every square of étale charts at `x`. -/
@[stacks 04RE]
abbrev HoldsOnEveryEtaleChartAtPoint
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (f : F ⟶ G) (x : points B S hS F) : Prop :=
  ∀ c : EtaleChartAtPoint B S hS f x,
    Q (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
      (c.sourcePoint B S hS))

/-- The morphism `f` has `Q` on some square of étale charts at `x`. -/
abbrev HoldsOnSomeEtaleChartAtPoint
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (f : F ⟶ G) (x : points B S hS F) : Prop :=
  ∃ c : EtaleChartAtPoint B S hS f x,
    Q (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
      (c.sourcePoint B S hS))

/-- The field-valued point of a scheme that a field-valued point of its presheaf defines. -/
noncomputable def schemeFieldValuedPoint (U : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    _root_.AlgebraicGeometry.FieldValuedPoint ((BigFppfOver.toScheme B S hS).obj U) where
  carrier := p.carrier
  map := (BigFppfOver.toScheme B S hS).map p.value

/-- Field-valued points of a representable presheaf that define the same point have the same image
in the scheme. -/
theorem schemePoint_eq_of_class_eq (U : BigFppfOver B S hS)
    (p q : FieldValuedPoint B S hS (yoneda.obj U))
    (h : p.class B S hS (yoneda.obj U) = q.class B S hS (yoneda.obj U)) :
    schemePoint B S hS U p = schemePoint B S hS U q := by
  obtain ⟨r, hrp, hrq⟩ := (FieldValuedPoint.class_eq_class_iff B S hS (yoneda.obj U) p q).mp h
  have hdom {v : FieldValuedPoint B S hS (yoneda.obj U)}
      (hv : FieldValuedPoint.Dominates B S hS (yoneda.obj U) r v) :
      _root_.AlgebraicGeometry.FieldValuedPoint.Dominates
        (schemeFieldValuedPoint B S hS U r) (schemeFieldValuedPoint B S hS U v) := by
    obtain ⟨f, hf⟩ := hv
    refine ⟨(BigFppfOver.toScheme B S hS).map f, ?_⟩
    change (BigFppfOver.toScheme B S hS).map f ≫
      (BigFppfOver.toScheme B S hS).map v.value =
      (BigFppfOver.toScheme B S hS).map r.value
    have hf' : f ≫ v.value = r.value := by
      change (yoneda.obj U).map f.op v.value = r.value at hf
      simp only [yoneda_obj_map, Quiver.Hom.unop_op] at hf
      change f ≫ v.value = r.value at hf
      exact hf
    rw [← Functor.map_comp, hf']
  exact (_root_.AlgebraicGeometry.FieldValuedPoint.hasCommonExtension_iff_point_eq
    (schemeFieldValuedPoint B S hS U p) (schemeFieldValuedPoint B S hS U q)).mp
      ⟨schemeFieldValuedPoint B S hS U r, hdom hrp, hdom hrq⟩

/-- A morphism of algebraic spaces has a square of étale charts at every point of its source. -/
theorem exists_etaleChartAtPoint
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (x : points B S hS F) :
    Nonempty (EtaleChartAtPoint B S hS f x) := by
  obtain ⟨V, b, hbSurjective, hbEtale⟩ := hG.exists_atlas
  obtain ⟨U, a, α, hcomm, haSurjective, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hF hG f V b hbSurjective hbEtale
  obtain ⟨y, hy⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).mp
    haSurjective x
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  exact ⟨{ U := U
           V := V
           a := a
           b := b
           h := α
           a_etale := haEtale
           b_etale := hbEtale
           comm := hcomm.symm
           representative := p
           point := IsLocalRing.closedPoint p.carrier
           maps_to := hy }⟩

/-- An étale-local property of germs passes between the two rows of a square with étale columns. -/
private theorem iff_ofSchemeHom_of_etale_square
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    {U' V' W Z : Scheme.{u}} (u : W ⟶ U') (t : Z ⟶ V') (k : W ⟶ Z) (h : U' ⟶ V')
    (hu : Etale u) (ht : Etale t) (hkt : k ≫ t = u ≫ h) (w : W) :
    Q (MorphismOfGerms.ofSchemeHom h (u w)) ↔ Q (MorphismOfGerms.ofSchemeHom k w) := by
  have hpt : t (k w) = h (u w) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun g ↦ g w) hkt
  refine hQ.iff_of_etale_square (MorphismOfGerms.ofSchemeHom u w)
    (MorphismOfGerms.ofSchemeHomOfEq t (k w) (h (u w)) hpt)
    (MorphismOfGerms.ofSchemeHom k w) (MorphismOfGerms.ofSchemeHom h (u w))
    (MorphismOfGerms.isEtale_ofSchemeHomOfEq _ _ _ _ hu)
    (MorphismOfGerms.isEtale_ofSchemeHomOfEq _ _ _ _ ht) ?_
  rw [MorphismOfGerms.ofSchemeHomOfEq_comp, MorphismOfGerms.ofSchemeHomOfEq_comp]
  congr 1

/-- Let `u : W ⟶ U`. If the image under `u` of a field-valued point of `W` factors through the
field-valued point `q` of `U`, then the two have the same image in the scheme `U`. -/
private theorem map_closedPoint_eq_of_comp_eq (U W : BigFppfOver B S hS) (u : W ⟶ U)
    (pw : FieldValuedPoint B S hS (yoneda.obj W)) (q : FieldValuedPoint B S hS (yoneda.obj U))
    (t : Spec (.of q.carrier)) (e : pw.siteObject B S hS (yoneda.obj W) ⟶ q.siteObject B S hS _)
    (he : e ≫ q.value = pw.value ≫ u) :
    (BigFppfOver.toScheme B S hS).map u
      ((BigFppfOver.toScheme B S hS).map pw.value (IsLocalRing.closedPoint pw.carrier)) =
    (BigFppfOver.toScheme B S hS).map q.value t := by
  have hclass : (FieldValuedPoint.map B S hS (yoneda.obj W) (yoneda.map u) pw).class
      B S hS (yoneda.obj U) = q.class B S hS (yoneda.obj U) := by
    apply FieldValuedPoint.class_eq_class_of_hasCommonExtension
    exact ⟨_, FieldValuedPoint.dominates_refl B S hS (yoneda.obj U) _, e, he⟩
  rw [Subsingleton.elim t (IsLocalRing.closedPoint q.carrier)]
  exact schemePoint_eq_of_class_eq B S hS U _ q hclass

/-- The section of `F` that a morphism to a field-valued point of a chart defines. -/
private theorem app_comp_value {U T : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) (e : T ⟶ p.siteObject B S hS (yoneda.obj U)) :
    a.app (Opposite.op T) (e ≫ p.value) =
      F.map e.op (FieldValuedPoint.map B S hS (yoneda.obj U) a p).value := by
  convert a.naturality_apply e.op p.value using 1 <;> rfl

/-- The fibre product `W` of two étale charts of `F` at the same point has a point over the points
of the two charts. -/
private theorem exists_etale_pullback_point {f : F ⟶ G} {x : points B S hS F}
    (c d : EtaleChartAtPoint B S hS f x) :
    ∃ (W : BigFppfOver B S hS) (u : W ⟶ c.U) (v : W ⟶ d.U)
      (w : (BigFppfOver.toScheme B S hS).obj W),
      Etale ((BigFppfOver.toScheme B S hS).map u) ∧ Etale ((BigFppfOver.toScheme B S hS).map v) ∧
      yoneda.map u ≫ c.a = yoneda.map v ≫ d.a ∧
      (BigFppfOver.toScheme B S hS).map u w = c.sourcePoint B S hS ∧
      (BigFppfOver.toScheme B S hS).map v w = d.sourcePoint B S hS := by
  obtain ⟨r, ⟨e, he⟩, ⟨e', he'⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS F
    (FieldValuedPoint.map B S hS (yoneda.obj c.U) c.a c.representative)
    (FieldValuedPoint.map B S hS (yoneda.obj d.U) d.a d.representative)).mp
      (by simpa only [pointsMap_class] using c.maps_to.trans d.maps_to.symm)
  have hij : yoneda.map (e ≫ c.representative.value) ≫ c.a =
      yoneda.map (e' ≫ d.representative.value) ≫ d.a := by
    apply (yonedaEquiv (X := r.siteObject B S hS F) (F := F)).injective
    exact ((app_comp_value B S hS c.a c.representative e).trans he).trans
      (he'.symm.trans (app_comp_value B S hS d.a d.representative e').symm)
  have hc := c.a_etale.rep
  let p : FieldValuedPoint B S hS (yoneda.obj (hc.pullback d.a)) :=
    { carrier := r.carrier
      contained := r.contained
      toBase := r.toBase
      value := hc.lift' _ _ hij }
  exact ⟨hc.pullback d.a, hc.fst' d.a, hc.snd d.a,
    (BigFppfOver.toScheme B S hS).map p.value (IsLocalRing.closedPoint p.carrier),
    d.a_etale.property c.a _ _ (hc.isPullback' d.a).flip,
    c.a_etale.property d.a _ _ (hc.isPullback' d.a), (hc.isPullback' d.a).w,
    map_closedPoint_eq_of_comp_eq B S hS c.U _ _ p c.representative c.point e
      (hc.lift'_fst _ _ hij).symm,
    map_closedPoint_eq_of_comp_eq B S hS d.U _ _ p d.representative d.point e'
      (hc.lift'_snd _ _ hij).symm⟩

/-- Two squares of étale charts at the same point give the same value of an étale-local property. -/
theorem chart_property_iff_of_pointedCharts
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    (f : F ⟶ G) (x : points B S hS F)
    (c d : EtaleChartAtPoint B S hS f x) :
    Q (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
      (c.sourcePoint B S hS)) ↔
    Q (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map d.h)
      (d.sourcePoint B S hS)) := by
  obtain ⟨W, u, v, w, hu, hv, huv, huw, hvw⟩ := exists_etale_pullback_point B S hS c d
  have hcomm : yoneda.map (u ≫ c.h) ≫ c.b = yoneda.map (v ≫ d.h) ≫ d.b := by
    simp only [Functor.map_comp, Category.assoc, c.comm, d.comm, reassoc_of% huv]
  have hb := c.b_etale.rep
  have hk := congrArg (BigFppfOver.toScheme B S hS).map (hb.lift'_fst _ _ hcomm)
  have hk' := congrArg (BigFppfOver.toScheme B S hS).map (hb.lift'_snd _ _ hcomm)
  simp only [Functor.map_comp] at hk hk'
  rw [← huw, ← hvw]
  exact (iff_ofSchemeHom_of_etale_square Q hQ _ _ _ _ hu
    (d.b_etale.property c.b _ _ (hb.isPullback' d.b).flip) hk w).trans
      (iff_ofSchemeHom_of_etale_square Q hQ _ _ _ _ hv
        (c.b_etale.property d.b _ _ (hb.isPullback' d.b)) hk' w).symm

/-- **Stacks 04NC, (1) ⟺ (2).** An étale-local property of germs holds on every square of étale
charts at a point if and only if it holds on one. -/
@[stacks 04NC "(1) ⟺ (2)"]
theorem holdsOnEveryEtaleChartAtPoint_iff_some
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (x : points B S hS F) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q f x ↔
      HoldsOnSomeEtaleChartAtPoint B S hS Q f x :=
  ⟨fun hall ↦ (exists_etaleChartAtPoint B S hS hF hG f x).elim fun c ↦ ⟨c, hall c⟩,
    fun ⟨c, hc⟩ d ↦ (chart_property_iff_of_pointedCharts B S hS Q hQ f x c d).mp hc⟩

/-- Let `α : U ⟶ V` be the morphism of a square of étale charts of `f : F ⟶ G` and let `u` be a
point of `U` over `x`. Then `f` has an étale-local property at `x` if and only if `α` has it at `u`.
-/
theorem holdsOnEveryEtaleChartAtPoint_iff_chartMap
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (x : points B S hS F)
    {U V : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (α : U ⟶ V)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : a ≫ f = yoneda.map α ≫ b)
    (u : points B S hS (yoneda.obj U)) (p : FieldValuedPoint B S hS (yoneda.obj U))
    (hp : p.class B S hS (yoneda.obj U) = u)
    (hu : pointsMap B S hS (yoneda.obj U) a u = x) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q f x ↔
      HoldsOnEveryEtaleChartAtPoint B S hS Q (yoneda.map α) u := by
  let cF : EtaleChartAtPoint B S hS f x :=
    { U := U
      V := V
      a := a
      b := b
      h := α
      a_etale := ha
      b_etale := hb
      comm := hcomm.symm
      representative := p
      point := IsLocalRing.closedPoint p.carrier
      maps_to := by simpa [hp] using hu }
  let cα : EtaleChartAtPoint B S hS (yoneda.map α) u :=
    { U := U
      V := V
      a := 𝟙 (yoneda.obj U)
      b := 𝟙 (yoneda.obj V)
      h := α
      a_etale := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj U))
      b_etale := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj V))
      comm := by simp
      representative := p
      point := IsLocalRing.closedPoint p.carrier
      maps_to := by rwa [pointsMap_id] }
  exact ⟨fun h ↦ (holdsOnEveryEtaleChartAtPoint_iff_some B S hS Q hQ
      (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)
      (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V) (yoneda.map α) u).mpr
        ⟨cα, h cF⟩,
    fun h ↦ (holdsOnEveryEtaleChartAtPoint_iff_some B S hS Q hQ hF hG f x).mpr ⟨cF, h cα⟩⟩

/-- An étale-local property holds on every square of étale charts at a point if and only if it holds
on a given one. Here `F` and `G` need not be algebraic spaces. -/
theorem holdsOnEveryEtaleChartAtPoint_iff_of_chart
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    (f : F ⟶ G) (x : points B S hS F) (c : EtaleChartAtPoint B S hS f x) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q f x ↔
      Q (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
        (c.sourcePoint B S hS)) :=
  ⟨fun h ↦ h c, fun hc d ↦ (chart_property_iff_of_pointedCharts B S hS Q hQ f x c d).mp hc⟩

/-- The square of étale charts of a morphism of representable presheaves whose charts are the
identities. -/
def etaleChartAtPointOfId (U V : BigFppfOver B S hS) (h : U ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) (t : Spec (.of p.carrier)) :
    EtaleChartAtPoint B S hS (yoneda.map h) (p.class B S hS (yoneda.obj U)) where
  U := U
  V := V
  a := 𝟙 _
  b := 𝟙 _
  h := h
  a_etale := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj U))
  b_etale := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj V))
  comm := by simp
  representative := p
  point := t
  maps_to := by
    change (FieldValuedPoint.map B S hS (yoneda.obj U) (𝟙 (yoneda.obj U)) p).class
      B S hS (yoneda.obj U) = p.class B S hS (yoneda.obj U)
    cases p
    rfl

end AlgebraicGeometry.Space

end
