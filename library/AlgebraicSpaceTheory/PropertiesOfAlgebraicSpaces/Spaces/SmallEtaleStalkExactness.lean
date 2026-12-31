/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily

/-!
# The geometric points of an algebraic space detect exactness

Let `X` be an algebraic space over `S`.  A morphism of sheaves of sets on the small étale site of
`X` is injective, or locally surjective, exactly when its maps on the stalks at the geometric points
are injective, or surjective.  The geometric points form a conservative family of points of the
small étale site.

## Main results

* `AlgebraicGeometry.Space.injective_iff_stalkSetMap_injective`: injectivity is detected on stalks.
* `AlgebraicGeometry.Space.surjective_iff_stalkSetMap_surjective`: local surjectivity is detected on
  stalks.
* `AlgebraicGeometry.Space.isConservativeFamilyOfPoints_etaleSitePoint`: the geometric points form a
  conservative family of points.
* `AlgebraicGeometry.Space.presheafSetStalk_preservesFiniteLimits`: the stalk of a presheaf of sets
  preserves finite limits.
* `AlgebraicGeometry.Space.exists_geo_lift_at_chart_point`: every point of an étale chart lies in
  the image of a lift of a geometric point.

## References

* [Stacks Project, Tag 04K1](https://stacks.math.columbia.edu/tag/04K1)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The spectrum of the algebraic closure of a field `K` is no larger than that of `K`. -/
private theorem size_spec_algebraicClosure_le (K : Type u) [Field K] :
    (Spec (.of (AlgebraicClosure K))).size ≤ (Spec (.of K)).size := by
  rw [Scheme.size_Spec, Scheme.size_Spec]
  exact max_le (le_max_left _ _)
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (AlgebraicClosure K)).trans (max_comm _ _).le)

/-- Every point of an étale chart of `X` lies in the image of a lift of a geometric point of `X`. -/
theorem exists_geo_lift_at_chart_point (U : SmallEtale B S hS X)
    (z : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X).obj U)) :
    ∃ (x : GeometricPoint B S hS X), ∃ p : GeometricFiber B S hS X x U,
      ∃ z' : (BigFppfOver.toScheme B S hS).obj x.val.siteObject,
        ((BigFppfOver.toScheme B S hS).map p.1) z' = z := by
  let A := (SmallEtale.toOver B S hS X).obj U
  let T := (BigFppfOver.toScheme B S hS).obj A
  let L := AlgebraicClosure (T.residueField z)
  have hL : B.Contains (Spec (.of L)) := (size_spec_algebraicClosure_le _).trans_lt
    (B.residueField_spec_contains A.left.property z)
  let g : Spec (.of L) ⟶ Spec (T.residueField z) :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField z) L))
  let H : Spec (.of L) ⟶ T := g ≫ T.fromSpecResidueField z
  let q : FieldValuedPoint B S hS (yoneda.obj A) :=
    ⟨L, hL, H ≫ A.hom.hom, BigFppfOver.siteMapOver B S hS A hL H⟩
  refine ⟨⟨FieldValuedPoint.map B S hS _ U.obj.hom q, inferInstanceAs (IsAlgClosed L)⟩,
    ⟨q.value, rfl⟩, (default : Spec (.of L)), ?_⟩
  exact (Scheme.Hom.comp_apply g (T.fromSpecResidueField z) _).trans
    (T.fromSpecResidueField_apply z _)

include hX

/-- The opposite of the category of small étale neighbourhoods of a geometric point is filtered. -/
private theorem smallEtaleNeighborhood_isFiltered (x : GeometricPoint B S hS X) :
    IsFiltered (SmallEtaleNeighborhood x)ᵒᵖ :=
  have := isCofiltered_smallEtaleNeighborhood B S hS X hX x
  inferInstance

/-- A morphism of presheaves of sets which is injective on sections is injective on stalks. -/
private theorem stalkSetMap_injective_of_components
    {P Q : (SmallEtale B S hS X)ᵒᵖ ⥤ Type w} (x : GeometricPoint B S hS X) (α : P ⟶ Q)
    (hα : ∀ U, Function.Injective (α.app (Opposite.op U))) :
    Function.Injective (stalkSetMap x α) := by
  intro a b hab
  induction a using Quot.inductionOn with
  | _ a =>
    induction b using Quot.inductionOn with
    | _ b =>
      have := smallEtaleNeighborhood_isFiltered B S hS X hX x
      change (SmallEtaleNeighborhood.sections (x := x) Q).ιColimitType
          a.1 (α.app (Opposite.op a.1.unop.chart) a.2) =
        (SmallEtaleNeighborhood.sections (x := x) Q).ιColimitType
          b.1 (α.app (Opposite.op b.1.unop.chart) b.2) at hab
      obtain ⟨k, f, g, h⟩ :=
        (Functor.ιColimitType_eq_iff_of_isFiltered
          (F := SmallEtaleNeighborhood.sections (x := x) Q)
          (j := a.1) (j' := b.1)
          (x := α.app (Opposite.op a.1.unop.chart) a.2)
          (y := α.app (Opposite.op b.1.unop.chart) b.2)).mp hab
      apply Functor.ιColimitType_eq_of_map_eq_map
        (F := SmallEtaleNeighborhood.sections (x := x) P) a.2 b.2 f g
      apply hα k.unop.chart
      simpa [SmallEtaleNeighborhood.sections] using h

/-- A sieve on an étale chart is a covering if every lift of a geometric point to the chart lifts to
a member of the sieve. -/
private theorem smallEtale_sieve_of_geometric_lifts (U : SmallEtale B S hS X) (R : Sieve U)
    (h : ∀ (x : GeometricPoint B S hS X) (p : (etaleSitePoint B S hS X x hX).fiber.obj U),
      ∃ (V : SmallEtale B S hS X) (g : V ⟶ U), R g ∧
        ∃ q : (etaleSitePoint B S hS X x hX).fiber.obj V,
          (etaleSitePoint B S hS X x hX).fiber.map g q = p) :
    R ∈ SmallEtale.topology B S hS X U := by
  apply smallEtale_sieve_of_pointwise_covering B S hS X U R
  intro z
  obtain ⟨x, p, z', hz⟩ := exists_geo_lift_at_chart_point B S hS X U z
  obtain ⟨V, g, hg, q, hq⟩ := h x p
  refine ⟨V, g, hg, (BigFppfOver.toScheme B S hS).map q.1 z', ?_⟩
  have hm : q.1 ≫ (SmallEtale.toOver B S hS X).map g = p.1 := congrArg Subtype.val hq
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, hm]
  exact hz

/-! ### Morphisms of sheaves of sets -/

/-- A morphism of sheaves of sets on the small étale site of an algebraic space is injective on
sections exactly when it is injective on the stalks at all geometric points. -/
@[stacks 04K5 "injectivity", sga "4 VIII 3.6" "injectivity clause"]
theorem injective_iff_stalkSetMap_injective
    {F G : Sheaf (SmallEtale.topology B S hS X) (Type w)} (a : F ⟶ G) :
    (∀ U : SmallEtale B S hS X, Function.Injective (a.hom.app (Opposite.op U))) ↔
      ∀ x : GeometricPoint B S hS X, Function.Injective (stalkSetMap x a.hom) := by
  refine ⟨fun ha x ↦ stalkSetMap_injective_of_components B S hS X hX x a.hom ha,
    fun ha U s t hst ↦ ?_⟩
  have hcover : Presheaf.equalizerSieve (F := F.obj) s t ∈ SmallEtale.topology B S hS X U := by
    refine smallEtale_sieve_of_geometric_lifts B S hS X hX U _ fun x p ↦ ?_
    let j : (SmallEtaleNeighborhood x)ᵒᵖ := Opposite.op ⟨U, p.1, p.2⟩
    let d := SmallEtaleNeighborhood.sections (x := x) F.obj
    have := smallEtaleNeighborhood_isFiltered B S hS X hX x
    have hgerm : d.ιColimitType j s = d.ιColimitType j t :=
      ha x (congrArg ((SmallEtaleNeighborhood.sections (x := x) G.obj).ιColimitType j) hst)
    obtain ⟨k, f, h⟩ :=
      (Functor.ιColimitType_eq_iff_of_isFiltered' (F := d) (j := j) s t).mp hgerm
    exact ⟨k.unop.chart, f.unop.hom, h, ⟨k.unop.point, k.unop.point_comp⟩,
      Subtype.ext f.unop.point_comp⟩
  exact (((isSheaf_iff_isSheaf_of_type
    (SmallEtale.topology B S hS X) F.obj).1 F.property).isSeparated _ hcover).ext fun _ _ hg ↦ hg

/-- A locally surjective morphism of sheaves of sets is surjective on stalks. -/
private theorem stalkSetMap_surjective_of_isLocallySurjective
    {F G : Sheaf (SmallEtale.topology B S hS X) (Type w)} (a : F ⟶ G)
    (ha : Sheaf.IsLocallySurjective a) (x : GeometricPoint B S hS X) :
    Function.Surjective (stalkSetMap x a.hom) := by
  intro y
  obtain ⟨N, b, rfl⟩ :=
    (SmallEtaleNeighborhood.sections (x := x) G.obj).ιColimitType_jointly_surjective y
  have : Presheaf.IsLocallySurjective (SmallEtale.topology B S hS X) a.hom := ha
  obtain ⟨V, g, ⟨s, hs⟩, p, hp⟩ := (etaleSitePoint B S hS X x hX).jointly_surjective
    (Presheaf.imageSieve a.hom b)
    (Presheaf.imageSieve_mem (SmallEtale.topology B S hS X) a.hom b)
    (⟨N.unop.point, N.unop.point_comp⟩ : (geometricFiber B S hS X x).obj N.unop.chart)
  let N' : SmallEtaleNeighborhood x := ⟨V, p.1, p.2⟩
  let r : N' ⟶ N.unop := ⟨g, congrArg Subtype.val hp⟩
  refine ⟨(SmallEtaleNeighborhood.sections (x := x) F.obj).ιColimitType (Opposite.op N') s, ?_⟩
  refine Functor.ιColimitType_eq_of_map_eq_map
    (F := SmallEtaleNeighborhood.sections (x := x) G.obj)
    (j := Opposite.op N') (j' := N) _ _ (𝟙 _) r.op ?_
  simpa [N', r, SmallEtaleNeighborhood.sections] using hs

/-- A morphism of sheaves of sets which is surjective on all stalks is locally surjective. -/
private theorem isLocallySurjective_of_stalkSetMap_surjective
    {F G : Sheaf (SmallEtale.topology B S hS X) (Type w)} (a : F ⟶ G)
    (h : ∀ x : GeometricPoint B S hS X, Function.Surjective (stalkSetMap x a.hom)) :
    Sheaf.IsLocallySurjective a := by
  refine ⟨fun {U} b ↦ smallEtale_sieve_of_geometric_lifts B S hS X hX U _ fun x p ↦ ?_⟩
  let N : (SmallEtaleNeighborhood x)ᵒᵖ := Opposite.op ⟨U, p.1, p.2⟩
  let e := SmallEtaleNeighborhood.sections (x := x) G.obj
  obtain ⟨c, hc⟩ := h x (e.ιColimitType N b)
  obtain ⟨j, s, rfl⟩ :=
    (SmallEtaleNeighborhood.sections (x := x) F.obj).ιColimitType_jointly_surjective c
  have := smallEtaleNeighborhood_isFiltered B S hS X hX x
  obtain ⟨k, f, g, hfg⟩ := (Functor.ιColimitType_eq_iff_of_isFiltered (F := e) (j := j) (j' := N)
    (x := a.hom.app (Opposite.op j.unop.chart) s) (y := b)).mp hc
  exact ⟨k.unop.chart, g.unop.hom, ⟨F.obj.map f.unop.hom.op s,
    (NatTrans.naturality_apply a.hom f.unop.hom.op s).trans hfg⟩,
    ⟨k.unop.point, k.unop.point_comp⟩, Subtype.ext g.unop.point_comp⟩

/-- A morphism of sheaves of sets on the small étale site of an algebraic space is locally
surjective exactly when it is surjective on the stalks at all geometric points. -/
@[stacks 04K5 "surjectivity", sga "4 VIII 3.6" "surjectivity clause"]
theorem surjective_iff_stalkSetMap_surjective
    {F G : Sheaf (SmallEtale.topology B S hS X) (Type w)} (a : F ⟶ G) :
    Sheaf.IsLocallySurjective a ↔
      ∀ x : GeometricPoint B S hS X, Function.Surjective (stalkSetMap x a.hom) :=
  ⟨stalkSetMap_surjective_of_isLocallySurjective B S hS X hX a,
    isLocallySurjective_of_stalkSetMap_surjective B S hS X hX a⟩

/-! ### Sheafification -/

omit hX in
/-- Presheaves of abelian groups in the universe `max (u + 1) w` on the small étale site have
sheafifications. The instance is local, since instance search on sheaves in the universe `u` fails
on its universe constraint. -/
local instance hasSheafify_smallEtale_addCommGrpCat :
    HasSheafify (SmallEtale.topology B S hS X) AddCommGrpCat.{max (u + 1) w} := by
  let _ : EssentiallySmall.{max (u + 1) w} (SmallEtale B S hS X) :=
    essentiallySmallSelf.{w, u, u + 1} _
  let _ : HasSheafify ((equivSmallModel.{max (u + 1) w}
        (SmallEtale B S hS X)).inverse.inducedTopology (SmallEtale.topology B S hS X))
      AddCommGrpCat.{max (u + 1) w} := inferInstance
  exact hasSheafifyEssentiallySmallSite.{u, _, u + 1, _, max (u + 1) w} _ _

/-! ### The conservative family of geometric points -/

/-- The geometric points of an algebraic space form a conservative family of points of its small
étale site. -/
theorem isConservativeFamilyOfPoints_etaleSitePoint :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj
        (fun x : GeometricPoint B S hS X ↦ etaleSitePoint B S hS X x hX)) := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro U R hR
  apply smallEtale_sieve_of_geometric_lifts B S hS X hX
  intro x p
  have hmem := ObjectProperty.ofObj_apply
    (fun y : GeometricPoint B S hS X ↦ etaleSitePoint B S hS X y hX) x
  obtain ⟨V, g, hg, q, hq⟩ := hR ⟨etaleSitePoint B S hS X x hX, hmem⟩ p
  exact ⟨V, g, hg, q, hq⟩

/-! ### Finite limits -/

/-- The fibre at the point of the site given by a geometric point `x` is the stalk at `x`, for
presheaves with values in a category with the necessary colimits. -/
private noncomputable def pointPresheafStalkIso {A : Type v} [Category A]
    [HasColimitsOfSize.{u, u} A] (x : GeometricPoint B S hS X)
    [HasColimitsOfShape (SmallEtaleNeighborhood x)ᵒᵖ A] :
    (etaleSitePoint B S hS X x hX).presheafFiber (A := A) ≅ stalkFunctor A x :=
  have : HasColimitsOfShape (geometricFiber B S hS X x).Elementsᵒᵖ A :=
    inferInstanceAs (HasColimitsOfShape (etaleSitePoint B S hS X x hX).fiber.Elementsᵒᵖ A)
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft (SmallEtaleNeighborhood x)ᵒᵖ
      (SmallEtale B S hS X)ᵒᵖ A).obj
    { obj := fun U ↦ Opposite.op U.unop.chart
      map := fun f ↦ f.unop.hom.op })
    (Functor.Final.colimIso (neighborhoodFiberElementsEquiv B S hS X x).symm.op.functor)

/-- The two definitions of the stalk of a presheaf of sets agree. -/
private noncomputable def stalkCatSetIso (x : GeometricPoint B S hS X) :
    stalkFunctor (Type (max (u + 1) w)) x ≅ stalkSetFunctor x := by
  refine NatIso.ofComponents
    (fun P ↦ Equiv.toIso (Types.colimitEquivColimitType
      (SmallEtaleNeighborhood.sections (x := x) P))) ?_
  intro P Q α
  apply colimit.hom_ext
  intro U
  change colimit.ι (SmallEtaleNeighborhood.sections (x := x) P) U ≫
      (stalkFunctor (Type (max (u + 1) w)) x).map α ≫
        (Types.colimitEquivColimitType
          (SmallEtaleNeighborhood.sections (x := x) Q)).toIso.hom =
    colimit.ι (SmallEtaleNeighborhood.sections (x := x) P) U ≫
      (Types.colimitEquivColimitType
        (SmallEtaleNeighborhood.sections (x := x) P)).toIso.hom ≫
          (stalkSetFunctor x).map α
  rw [← Category.assoc, stalkFunctor_ι_map, Category.assoc]
  apply ConcreteCategory.hom_ext
  intro a
  change Types.colimitEquivColimitType (SmallEtaleNeighborhood.sections (x := x) Q)
      ((colimit.ι (SmallEtaleNeighborhood.sections (x := x) Q) U)
        (α.app (Opposite.op U.unop.chart) a)) =
    (stalkSetFunctor x).map α
      (Types.colimitEquivColimitType (SmallEtaleNeighborhood.sections (x := x) P)
        ((colimit.ι (SmallEtaleNeighborhood.sections (x := x) P) U) a))
  rw [Types.colimitEquivColimitType_apply]
  conv_rhs => rw [Types.colimitEquivColimitType_apply]
  rfl

/-- The functor which raises the values of a presheaf of sets to a larger universe. -/
private noncomputable def liftSetPresheafFunctor :
    ((SmallEtale B S hS X)ᵒᵖ ⥤ Type w) ⥤
      ((SmallEtale B S hS X)ᵒᵖ ⥤ Type (max (u + 1) w)) :=
  (Functor.whiskeringRight _ _ _).obj (uliftFunctor.{u + 1, w})

/-- Raising the values of a diagram of sets to a larger universe does not change its colimit. -/
private noncomputable def liftColimitTypeEquiv {J : Type (u + 1)} [Category.{u} J]
    (P : J ⥤ Type w) :
    (P ⋙ uliftFunctor.{u + 1, w}).ColimitType ≃ P.ColimitType := by
  classical
  refine
    { toFun := Quot.lift (fun z ↦ P.ιColimitType z.1 z.2.down) ?_
      invFun := Quot.lift
        (fun z ↦ (P ⋙ uliftFunctor.{u + 1, w}).ιColimitType z.1 (ULift.up z.2)) ?_
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨f, h⟩
    exact Quot.sound ⟨f, congrArg ULift.down h⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨f, h⟩
    exact Quot.sound ⟨f, congrArg ULift.up h⟩
  · rintro ⟨i, a⟩
    rfl
  · rintro ⟨i, a⟩
    rfl

/-- Raising the values of a presheaf of sets to a larger universe does not change its stalk. -/
private noncomputable def stalkSetLiftIso (x : GeometricPoint B S hS X) :
    stalkSetFunctor x ≅
      liftSetPresheafFunctor.{u, w} B S hS X ⋙ stalkSetFunctor x := by
  refine NatIso.ofComponents (fun P ↦ Equiv.toIso (liftColimitTypeEquiv
    (SmallEtaleNeighborhood.sections (x := x) P)).symm) ?_
  intro P Q α
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨U, a, rfl⟩ :=
    (SmallEtaleNeighborhood.sections (x := x) P).ιColimitType_jointly_surjective z
  rfl

/-- The fibre at the point of the site given by a geometric point `x`, after raising the universe,
is the stalk of a presheaf of sets at `x`. -/
private noncomputable def pointSetStalkIso (x : GeometricPoint B S hS X) :
    liftSetPresheafFunctor.{u, w} B S hS X ⋙
        (etaleSitePoint B S hS X x hX).presheafFiber (A := Type (max (u + 1) w)) ≅
      stalkSetFunctor x :=
  (Functor.isoWhiskerLeft _ (pointPresheafStalkIso B S hS X hX
      (A := Type (max (u + 1) w)) x)).trans
    ((Functor.isoWhiskerLeft _ (stalkCatSetIso B S hS X x)).trans
      (stalkSetLiftIso B S hS X x).symm)

omit hX in
/-- The fibre functor of a point of a site on presheaves of sets preserves finite limits. -/
private theorem pointFiber_preservesFiniteLimits {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (p : J.Point.{u}) :
    PreservesFiniteLimits (p.presheafFiber (A := Type (max (u + 1) w))) := by
  change PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ _).obj (Functor.Elements.π p.fiber).op ⋙
      colim (J := p.fiber.Elementsᵒᵖ) (C := Type (max (u + 1) w)))
  exact comp_preservesFiniteLimits _ _

/-- The stalk at a geometric point of a presheaf of sets on the small étale site preserves finite
limits. -/
@[stacks 04K1 "part (4): presheaf sets, finite limits"]
theorem presheafSetStalk_preservesFiniteLimits (x : GeometricPoint B S hS X) :
    PreservesFiniteLimits
      (stalkSetFunctor x : ((SmallEtale B S hS X)ᵒᵖ ⥤ Type w) ⥤ Type (max (u + 1) w)) := by
  have : PreservesFiniteLimits (liftSetPresheafFunctor.{u, w} B S hS X) := by
    dsimp [liftSetPresheafFunctor]
    infer_instance
  have : PreservesFiniteLimits ((etaleSitePoint B S hS X x hX).presheafFiber
    (A := Type (max (u + 1) w))) := pointFiber_preservesFiniteLimits _
  exact preservesFiniteLimits_of_natIso (pointSetStalkIso B S hS X hX x)

end AlgebraicGeometry.Space

end
