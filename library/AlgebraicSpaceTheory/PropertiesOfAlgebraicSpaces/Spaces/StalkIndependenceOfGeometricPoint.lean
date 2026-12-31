/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StalkIndependenceOfGeometricPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The stalks at geometric points above the same point

Let $F$ be an algebraic space over $S$ and let $y$ and $x$ be geometric points of $F$ such that $y$
factors through $x$. The étale neighbourhoods of $x$ and of $y$ are the same, and so are the stalks.
Two geometric points above the same point of $|F|$ have a common extension, so their stalks are
isomorphic.

## Main definitions

* `AlgebraicGeometry.Space.neighborhoodAlong`: an étale neighbourhood of $x$ as one of $y$.
* `AlgebraicGeometry.Space.stalkSetFunctorIsoAlong`: the isomorphism of the stalks at $x$ and at
  $y$.

## Main results

* `AlgebraicGeometry.Space.GeometricPoint.exists_common_extension`: two geometric points above the
  same point have a common extension.
* `AlgebraicGeometry.Space.neighborhoodAlong_initial`: the functor from the neighbourhoods of $x$ to
  those of $y$ is initial.
* `AlgebraicGeometry.Space.stalkSetFunctor_iso_of_liesOver`: the stalks at two geometric points
  above the same point are isomorphic.

## References

* [Stacks Project, Tag 04K4](https://stacks.math.columbia.edu/tag/04K4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v w

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Domination of field-valued points is transitive. -/
theorem FieldValuedPoint.dominates_trans {a b c : FieldValuedPoint B S hS F}
    (hab : FieldValuedPoint.Dominates B S hS F a b)
    (hbc : FieldValuedPoint.Dominates B S hS F b c) :
    FieldValuedPoint.Dominates B S hS F a c := by
  obtain ⟨f, hf⟩ := hab
  obtain ⟨g, hg⟩ := hbc
  refine ⟨f ≫ g, ?_⟩
  change F.map (f ≫ g).op c.value = a.value
  rw [CategoryTheory.op_comp, Functor.map_comp]
  change F.map f.op (F.map g.op c.value) = a.value
  rw [hg, hf]

/-- Two geometric points above the same point of the space are dominated by a third geometric point.
-/
theorem GeometricPoint.exists_common_extension {x : points B S hS F}
    (p q : GeometricPoint B S hS F) (hp : p.LiesOver x) (hq : q.LiesOver x) :
    ∃ r : GeometricPoint B S hS F,
      FieldValuedPoint.Dominates B S hS F r.val p.val ∧
        FieldValuedPoint.Dominates B S hS F r.val q.val := by
  classical
  obtain ⟨a, hap, haq⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS F p.val q.val).mp (hp.trans hq.symm)
  let L := AlgebraicClosure a.carrier
  let : Field L := inferInstance
  let : IsAlgClosed L := AlgebraicClosure.isAlgClosed a.carrier
  have hLCard : Cardinal.mk L ≤ max (Cardinal.mk a.carrier) ℵ₀ := by
    dsimp [L]
    exact Algebra.IsAlgebraic.cardinalMk_le_max _ _
  have hLSize : (Spec (CommRingCat.of L)).size < B.cutoff :=
    Scheme.size_Spec_lt_of_mk_le_max B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
      a.contained (by simpa [max_comm] using hLCard)
  let φ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of a.carrier) :=
    Spec.map (CommRingCat.ofHom (algebraMap a.carrier L))
  let φBelow : B.inclusion.obj (B.obj hLSize) ⟶ B.inclusion.obj (B.obj a.contained) := φ
  let e₀ : B.obj hLSize ⟶ B.obj a.contained := B.inclusion.preimage φBelow
  let zToBase : Spec (CommRingCat.of L) ⟶ S := B.inclusion.map (e₀ ≫ a.siteObject.hom)
  let siteL : BigFppfOver B S hS := Over.mk (⟨zToBase⟩ : B.obj hLSize ⟶ B.obj hS)
  let f : siteL ⟶ a.siteObject := Over.homMk e₀ rfl
  let r : FieldValuedPoint B S hS F :=
    { carrier := L
      field := inferInstance
      contained := hLSize
      toBase := zToBase
      value := F.map f.op a.value }
  have har : FieldValuedPoint.Dominates B S hS F r a := ⟨f, rfl⟩
  exact ⟨⟨r, inferInstance⟩, FieldValuedPoint.dominates_trans har hap,
    FieldValuedPoint.dominates_trans har haq⟩

/-- Let the geometric point $y$ be the composite of a morphism `f` with the geometric point $x$. The
functor from the étale neighbourhoods of $x$ to those of $y$ keeps the chart and composes the lift
of $x$ with `f`. -/
noncomputable def neighborhoodAlong {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) :
    SmallEtaleNeighborhood x ⥤ SmallEtaleNeighborhood y where
  obj U :=
    { chart := U.chart
      point := f ≫ U.point
      point_comp := by
        have hn' := congrArg (fun k ↦ k U.point) (U.chart.obj.hom.naturality f.op)
        have hh : U.chart.obj.hom.app (Opposite.op y.val.siteObject) (f ≫ U.point) =
            F.map f.op (U.chart.obj.hom.app (Opposite.op x.val.siteObject) U.point) := by
          simpa only [types_comp_apply, yoneda_obj_map, Quiver.Hom.unop_op,
            ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, Function.comp_apply] using hn'
        rw [U.point_comp, hf] at hh
        exact hh }
  map {U V} g :=
    { hom := g.hom
      point_comp := by
        simpa [Category.assoc] using congrArg (fun k ↦ f ≫ k) g.point_comp }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `AlgebraicGeometry.Space.neighborhoodAlong` keeps the chart. -/
@[simp]
theorem neighborhoodAlong_obj_chart {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) (U : SmallEtaleNeighborhood x) :
    ((neighborhoodAlong f hf).obj U).chart = U.chart := rfl

/-- The functor `AlgebraicGeometry.Space.neighborhoodAlong` composes the lift with `f`. -/
@[simp]
theorem neighborhoodAlong_obj_point {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) (U : SmallEtaleNeighborhood x) :
    ((neighborhoodAlong f hf).obj U).point = f ≫ U.point := rfl

/-- The functor `AlgebraicGeometry.Space.neighborhoodAlong` keeps the morphisms of charts. -/
@[simp]
theorem neighborhoodAlong_map_hom {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) {U V : SmallEtaleNeighborhood x} (g : U ⟶ V) :
    ((neighborhoodAlong f hf).map g).hom = g.hom := rfl

/-- A morphism `z` to the source of a chart `η` lifts the point `a` if and only if the composite of
`z` and `η` is the morphism given by `a`. -/
private theorem yoneda_map_comp_eq_iff {T U : BigFppfOver B S hS} (η : yoneda.obj U ⟶ F)
    (z : T ⟶ U) (a : F.obj (Opposite.op T)) :
    yoneda.map z ≫ η = yonedaEquiv.symm a ↔ η.app (Opposite.op T) z = a := by
  rw [Equiv.eq_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]

/-- A section of a morphism of schemes over $S$ is a morphism over $S$. -/
private theorem exists_map_toScheme_eq {T U : BigFppfOver B S hS} (g : U ⟶ T)
    (l : (BigFppfOver.toScheme B S hS).obj T ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (hl : l ≫ (BigFppfOver.toScheme B S hS).map g = 𝟙 _) :
    ∃ s : T ⟶ U, (BigFppfOver.toScheme B S hS).map s = l := by
  refine ⟨Over.homMk (B.inclusion.preimage l) (B.inclusion.map_injective ?_),
    B.inclusion.map_preimage l⟩
  rw [← Over.w g, Functor.map_comp, Functor.map_comp, B.inclusion.map_preimage, ← Category.assoc]
  exact (congrArg (· ≫ B.inclusion.map T.hom) hl).trans (Category.id_comp _)

/-- Let the geometric point $y$ be the composite of `f` with the geometric point $x$. Every étale
neighbourhood of $y$ is one of $x$: the lift of $y$ to the chart is the composite of `f` with a lift
of $x$. -/
theorem exists_neighborhood_map_of_dominates {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) (U : SmallEtaleNeighborhood y) :
    ∃ z : x.val.siteObject ⟶ U.chart.obj.left,
      U.chart.obj.hom.app (Opposite.op x.val.siteObject) z = x.val.value ∧ f ≫ z = U.point := by
  let G := BigFppfOver.toScheme B S hS
  let α : yoneda.obj x.val.siteObject ⟶ F := yonedaEquiv.symm x.val.value
  let hRep := U.chart.property.1
  have hα : yoneda.map f ≫ α = yonedaEquiv.symm y.val.value :=
    (yoneda_map_comp_eq_iff α f _).2 ((yonedaEquiv_symm_app_apply _ _ _).trans hf)
  have hcompat : yoneda.map U.point ≫ U.chart.obj.hom = yoneda.map f ≫ α :=
    ((yoneda_map_comp_eq_iff U.chart.obj.hom U.point _).2 U.point_comp).trans hα.symm
  let k := hRep.lift (yoneda.map U.point) f hcompat
  let : IsAlgClosed x.val.carrier := x.property
  obtain ⟨l, hl, hq⟩ := etale_field_map_factors x.val.carrier (G.map (hRep.snd α))
    (U.chart.property.2 α (hRep.fst α) (hRep.snd α) (hRep.isPullback α)) y.val.carrier (G.map k)
  obtain ⟨s, rfl⟩ := exists_map_toScheme_eq (hRep.snd α) l hl
  have hs : s ≫ hRep.snd α = 𝟙 _ := G.map_injective (by rw [G.map_comp, G.map_id]; exact hl)
  have hk : k = f ≫ s := G.map_injective (by
    rw [hq, ← G.map_comp, hRep.lift_snd, G.map_comp])
  refine ⟨s ≫ yoneda.preimage (hRep.fst α),
    (yoneda_map_comp_eq_iff U.chart.obj.hom _ _).1 ?_, yoneda.map_injective ?_⟩
  · rw [Functor.map_comp, Category.assoc, yoneda.map_preimage, hRep.w, ← Category.assoc,
      ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Functor.map_comp, Functor.map_comp, yoneda.map_preimage, ← Category.assoc,
      ← Functor.map_comp, ← hk, hRep.lift_fst]

/-- Two sections of an étale morphism to the spectrum of an algebraically closed field are equal if
their composites with a morphism from the spectrum of a field are. -/
private theorem section_ext_of_comp_eq {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject) {U : BigFppfOver B S hS}
    (g : U ⟶ x.val.siteObject) (hg : Etale ((BigFppfOver.toScheme B S hS).map g))
    {l l' : x.val.siteObject ⟶ U} (hl : l ≫ g = 𝟙 _) (hl' : l' ≫ g = 𝟙 _)
    (h : f ≫ l = f ≫ l') : l = l' := by
  let G := BigFppfOver.toScheme B S hS
  have hG : ∀ m, m ≫ g = 𝟙 x.val.siteObject → G.map m ≫ G.map g = 𝟙 _ := fun m hm ↦ by
    rw [← G.map_comp, hm, G.map_id]
  have hclosed : (G.map f) (IsLocalRing.closedPoint y.val.carrier) =
      IsLocalRing.closedPoint x.val.carrier :=
    Subsingleton.elim (α := PrimeSpectrum x.val.carrier) _ _
  have heval : G.map f ≫ G.map l = G.map f ≫ G.map l' := by
    rw [← G.map_comp, h, G.map_comp]
  have hpt := congrArg (fun q ↦ q (IsLocalRing.closedPoint y.val.carrier)) heval
  change (G.map l) ((G.map f) (IsLocalRing.closedPoint y.val.carrier)) =
    (G.map l') ((G.map f) (IsLocalRing.closedPoint y.val.carrier)) at hpt
  rw [hclosed] at hpt
  let : LocallyOfFiniteType (G.map g) := inferInstance
  let : IsAlgClosed x.val.carrier := x.property
  exact G.map_injective (AlgebraicGeometry.ext_of_apply_closedPoint_eq (G.map g) (hG l hl)
    (hG l' hl') hpt)

/-- Let the geometric point $y$ be the composite of `f` with the geometric point $x$. Two lifts of
$x$ to an étale chart are equal if their composites with `f` are. -/
theorem chartLift_unique_of_comp_eq {x y : GeometricPoint B S hS F}
    (f : y.val.siteObject ⟶ x.val.siteObject) (V : SmallEtaleNeighborhood y)
    (z z' : x.val.siteObject ⟶ V.chart.obj.left)
    (hz : V.chart.obj.hom.app (Opposite.op x.val.siteObject) z = x.val.value)
    (hz' : V.chart.obj.hom.app (Opposite.op x.val.siteObject) z' = x.val.value)
    (hext : f ≫ z = f ≫ z') : z = z' := by
  let α : yoneda.obj x.val.siteObject ⟶ F := yonedaEquiv.symm x.val.value
  let hRep := V.chart.property.1
  have hlift (w : x.val.siteObject ⟶ V.chart.obj.left)
      (hw : V.chart.obj.hom.app (Opposite.op x.val.siteObject) w = x.val.value) :
      yoneda.map w ≫ V.chart.obj.hom = yoneda.map (𝟙 x.val.siteObject) ≫ α := by
    rw [(yoneda_map_comp_eq_iff V.chart.obj.hom w _).2 hw, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hl : hRep.lift _ _ (hlift z hz) = hRep.lift _ _ (hlift z' hz') := by
    refine section_ext_of_comp_eq f (hRep.snd α)
      (V.chart.property.2 α (hRep.fst α) (hRep.snd α) (hRep.isPullback α))
      (hRep.lift_snd _ _ _) (hRep.lift_snd _ _ _) (hRep.hom_ext ?_ ?_)
    · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hRep.lift_fst,
        hRep.lift_fst, ← Functor.map_comp, ← Functor.map_comp, hext]
    · rw [Category.assoc, Category.assoc, hRep.lift_snd, hRep.lift_snd]
  apply yoneda.map_injective
  rw [← hRep.lift_fst _ _ (hlift z hz), hl, hRep.lift_fst]

/-- Let the geometric point $y$ of the algebraic space $F$ be the composite of `f` with the
geometric point $x$. The functor from the étale neighbourhoods of $x$ to those of $y$ is initial. -/
theorem neighborhoodAlong_initial (hF : IsAlgebraicSpace B S hS F)
    {x y : GeometricPoint B S hS F} (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) :
    Functor.Initial (neighborhoodAlong (B := B) (S := S) (hS := hS) (F := F) f hf) := by
  let T := neighborhoodAlong (B := B) (S := S) (hS := hS) (F := F) f hf
  have := isCofiltered_smallEtaleNeighborhood B S hS F hF x
  have := isCofiltered_smallEtaleNeighborhood B S hS F hF y
  apply Functor.initial_of_exists_of_isCofiltered T
  · intro V
    obtain ⟨z, hz, hfz⟩ := exists_neighborhood_map_of_dominates f hf V
    exact ⟨⟨V.chart, z, hz⟩, ⟨{
      hom := 𝟙 V.chart
      point_comp := (congrArg ((f ≫ z) ≫ ·) ((SmallEtale.toOver B S hS F).map_id _)).trans
        ((Category.comp_id _).trans hfz) }⟩⟩
  · intro V U s s'
    obtain ⟨W, a, ha⟩ := IsCofilteredOrEmpty.cone_maps s s'
    obtain ⟨z, hz, hfz⟩ := exists_neighborhood_map_of_dominates f hf W
    have hval : U.chart.obj.hom.app (Opposite.op x.val.siteObject)
        (z ≫ (SmallEtale.toOver B S hS F).map a.hom) = x.val.value := by
      refine (yoneda_map_comp_eq_iff U.chart.obj.hom _ _).1 ?_
      rw [Functor.map_comp, Category.assoc]
      exact (congrArg (yoneda.map z ≫ ·) (CostructuredArrow.w a.hom.hom)).trans
        ((yoneda_map_comp_eq_iff W.chart.obj.hom z _).2 hz)
    let t : (⟨W.chart, z, hz⟩ : SmallEtaleNeighborhood x) ⟶ U :=
      { hom := a.hom
        point_comp := chartLift_unique_of_comp_eq f (T.obj U) _ U.point hval U.point_comp
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfz).trans a.point_comp)) }
    let i : T.obj ⟨W.chart, z, hz⟩ ⟶ W :=
      { hom := 𝟙 W.chart
        point_comp := (congrArg ((f ≫ z) ≫ ·) ((SmallEtale.toOver B S hS F).map_id _)).trans
          ((Category.comp_id _).trans hfz) }
    have ht : T.map t = i ≫ a :=
      SmallEtaleNeighborhood.Hom.ext (Category.id_comp a.hom).symm
    exact ⟨_, t, by rw [ht, Category.assoc, ha, Category.assoc]⟩

/-- The bijection of the stalks at $x$ and at $y$ of a presheaf of sets, for a geometric point $y$
that is the composite of `f` with $x$. -/
noncomputable def stalkSetEquivAlong (hF : IsAlgebraicSpace B S hS F)
    {x y : GeometricPoint B S hS F} (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value)
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w) : stalkSet x P ≃ stalkSet y P := by
  classical
  let T := neighborhoodAlong (B := B) (S := S) (hS := hS) (F := F) f hf
  have : Functor.Initial T := neighborhoodAlong_initial hF f hf
  have : Functor.Final T.op := Functor.final_op_of_initial T
  change (SmallEtaleNeighborhood.sections (x := x) P).ColimitType ≃
    (SmallEtaleNeighborhood.sections (x := y) P).ColimitType
  exact Equiv.ofBijective
    (Functor.colimitTypePrecomp T.op (SmallEtaleNeighborhood.sections (x := y) P))
    (Functor.bijective_colimitTypePrecomp T.op (SmallEtaleNeighborhood.sections (x := y) P))

/-- The isomorphism of the stalk functors on presheaves of sets at $x$ and at $y$, for a geometric
point $y$ that is the composite of `f` with $x$. -/
noncomputable def stalkSetFunctorIsoAlong (hF : IsAlgebraicSpace B S hS F)
    {x y : GeometricPoint B S hS F} (f : y.val.siteObject ⟶ x.val.siteObject)
    (hf : F.map f.op x.val.value = y.val.value) :
    stalkSetFunctor.{u, w} x ≅ stalkSetFunctor.{u, w} y := by
  classical
  refine NatIso.ofComponents (fun P ↦ Equiv.toIso (stalkSetEquivAlong hF f hf P)) ?_
  intro P Q α
  ext z
  obtain ⟨U, a, rfl⟩ :=
    (SmallEtaleNeighborhood.sections (x := x) P).ιColimitType_jointly_surjective z
  rfl

/-- The stalk functors on presheaves of sets at two geometric points above the same point of an
algebraic space are isomorphic. -/
theorem stalkSetFunctor_iso_of_liesOver (hF : IsAlgebraicSpace B S hS F)
    {x : points B S hS F} (p q : GeometricPoint B S hS F)
    (hp : p.LiesOver x) (hq : q.LiesOver x) :
    Nonempty (stalkSetFunctor.{u, w} p ≅ stalkSetFunctor.{u, w} q) := by
  classical
  obtain ⟨r, ⟨fp, hfp⟩, ⟨fq, hfq⟩⟩ := GeometricPoint.exists_common_extension p q hp hq
  exact ⟨stalkSetFunctorIsoAlong hF fp hfp ≪≫ (stalkSetFunctorIsoAlong hF fq hfq).symm⟩

end AlgebraicGeometry.Space

end
