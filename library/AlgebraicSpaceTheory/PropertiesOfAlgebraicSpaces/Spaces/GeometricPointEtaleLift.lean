/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricPointEtaleLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; shorter proofs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Lifting geometric points along étale morphisms of algebraic spaces

Let `φ : U ⟶ X` be an étale morphism of algebraic spaces over `S`, let `x̄` be a geometric point of
`X`, and let `u` be a point of `U` above the image of `x̄`.  Then `x̄` lifts to a geometric point of
`U` over `u` with values in the same field.

## Main results

* `AlgebraicGeometry.etale_field_map_factors`: a field-valued point of an étale scheme over an
  algebraically closed field `k` factors through a `k`-point.
* `AlgebraicGeometry.Space.exists_geometricPoint_lift_of_isEtale`: the lift of a geometric point.

## References

* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `V` be étale over an algebraically closed field `k`.  Every point of `V` with values in a
field `L` factors through a `k`-point of `V`. -/
theorem etale_field_map_factors
    (k : Type u) [Field k] [IsAlgClosed k]
    {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) (hf : Etale f)
    (L : Type u) [Field L] (q : Spec (.of L) ⟶ V) :
    ∃ l : Spec (.of k) ⟶ V,
      l ≫ f = 𝟙 _ ∧ q = (q ≫ f) ≫ l := by
  obtain ⟨l, hl, hlq⟩ :=
    Scheme.exists_fac_of_etale_of_isSepClosed f (𝟙 _) (q default) (by subsingleton)
  have : Etale (l ≫ f) := hl ▸ inferInstance
  have : Etale l := .of_comp l f
  have : IsSplitMono l := .mk' ⟨f, hl⟩
  have : IsOpenImmersion l := .of_flat_of_mono l
  have hrange : Set.range q ⊆ Set.range l := by
    rintro _ ⟨y, rfl⟩
    exact ⟨default, by rw [hlq, Subsingleton.elim y default]⟩
  have hfac := IsOpenImmersion.lift_fac l q hrange
  have hqf : (IsOpenImmersion.lift l q hrange ≫ l) ≫ f = IsOpenImmersion.lift l q hrange := by
    rw [Category.assoc, hl, Category.comp_id]
  rw [hfac] at hqf
  exact ⟨l, hl, by rw [hqf, hfac]⟩

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of schemes `X ⟶ Y` over an object `Z` of the big fppf site over `S` is a morphism of
the site. -/
theorem exists_toScheme_map_eq {X Y Z : BigFppfOver B S hS} (f : Y ⟶ Z) (p : X ⟶ Z)
    (q : (BigFppfOver.toScheme B S hS).obj X ⟶ (BigFppfOver.toScheme B S hS).obj Y)
    (h : q ≫ (BigFppfOver.toScheme B S hS).map f = (BigFppfOver.toScheme B S hS).map p) :
    ∃ q' : X ⟶ Y, (BigFppfOver.toScheme B S hS).map q' = q ∧ q' ≫ f = p := by
  let q₀ : X.left ⟶ Y.left := B.inclusion.preimage q
  have hq₀ : B.inclusion.map q₀ = q := B.inclusion.map_preimage q
  have hleft : q₀ ≫ f.left = p.left := B.inclusion.map_injective (by
    rw [Functor.map_comp, hq₀]
    exact h)
  exact ⟨Over.homMk q₀ (by rw [← Over.w f, ← Category.assoc, hleft, Over.w p]), hq₀,
    Over.OverMorphism.ext hleft⟩

/-- Let `a : yoneda.obj A ⟶ X` be an étale chart, let `x` be a geometric point of `X`, and let `t`
be a point of the chart above its image.  Then `x` lifts to a geometric point of the chart
over `t`. -/
theorem exists_lift_to_chart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A : BigFppfOver B S hS}
    {a : yoneda.obj A ⟶ X}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (x : GeometricPoint B S hS X) (t : points B S hS (yoneda.obj A))
    (ht : pointsMap B S hS (yoneda.obj A) a t = x.image) :
    ∃ s : x.val.siteObject ⟶ A, a.app (Opposite.op x.val.siteObject) s = x.val.value ∧
      FieldValuedPoint.class B S hS (yoneda.obj A)
        ⟨x.val.carrier, x.val.contained, x.val.toBase, s⟩ =
        t := by
  let P := x.val.siteObject
  let g : yoneda.obj P ⟶ X := yonedaEquiv.symm x.val.value
  let p : FieldValuedPoint B S hS (yoneda.obj P) :=
    ⟨x.val.carrier, x.val.contained, x.val.toBase, 𝟙 P⟩
  have hg : g.app (Opposite.op P) (𝟙 P) = x.val.value := yonedaEquiv.apply_symm_apply x.val.value
  have hp : pointsMap B S hS (yoneda.obj P) g (p.class B S hS _) = x.image :=
    congrArg (fun v ↦ FieldValuedPoint.class B S hS X
      ⟨x.val.carrier, x.val.contained, x.val.toBase, v⟩) hg
  obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS (ha.rep.isPullback g) t _
    (ht.trans hp.symm)
  have : IsAlgClosed x.val.carrier := x.property
  have : Etale ((BigFppfOver.toScheme B S hS).map (ha.rep.snd g)) :=
    ha.property g (ha.rep.fst g) (ha.rep.snd g) (ha.rep.isPullback g)
  obtain ⟨l, hl, hlw⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Ω := x.val.carrier)
    ((BigFppfOver.toScheme B S hS).map (ha.rep.snd g)) (𝟙 _) (pointsToScheme B S hS _ w)
    (Subsingleton.elim (α := Spec (.of x.val.carrier)) _ _)
  obtain ⟨σ, hσ, hσg⟩ := exists_toScheme_map_eq (ha.rep.snd g) (𝟙 P) l
    (hl.trans ((BigFppfOver.toScheme B S hS).map_id P).symm)
  have hclass : FieldValuedPoint.class B S hS (yoneda.obj (ha.rep.pullback g))
      ⟨x.val.carrier, x.val.contained, x.val.toBase, σ⟩ = w := by
    refine injective_pointsToScheme B S hS _ (Eq.trans ?_ hlw)
    exact (congrArg (fun k : Spec (.of x.val.carrier) ⟶ _ ↦ k (IsLocalRing.closedPoint _)) hσ).trans
      (congrArg l (Subsingleton.elim _ _))
  refine ⟨(ha.rep.fst g).app (Opposite.op P) σ, ?_, ?_⟩
  · have h := congrArg (fun α ↦ α.app (Opposite.op P) σ) (ha.rep.w g)
    exact h.trans ((congrArg (g.app (Opposite.op P)) hσg).trans hg)
  · exact (congrArg (pointsMap B S hS _ (ha.rep.fst g)) hclass).trans hw

/-- Let `φ : U ⟶ X` be an étale morphism from an algebraic space, let `x` be a geometric point of
`X`, and let `u` be a point of `U` above its image.  Then the section of `x` lifts to a section of
`U` over the same field which gives the point `u`. -/
theorem exists_section_lift_of_isEtale {U X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U) {φ : U ⟶ X} (hφ : IsEtale B S hS φ)
    (x : GeometricPoint B S hS X) (u : points B S hS U)
    (hu : pointsMap B S hS U φ u = x.image) :
    ∃ s : U.obj (Opposite.op x.val.siteObject),
      φ.app (Opposite.op x.val.siteObject) s = x.val.value ∧
      FieldValuedPoint.class B S hS U ⟨x.val.carrier, x.val.contained, x.val.toBase, s⟩ = u := by
  obtain ⟨A, a, hsurj, hetale⟩ := hU.exists_atlas
  obtain ⟨t, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS U hU A a).1 hsurj u
  obtain ⟨s, hs, hst⟩ := exists_lift_to_chart (hφ A a hetale) x t
    ((pointsMap_comp_apply B S hS a φ t).trans hu)
  exact ⟨a.app (Opposite.op x.val.siteObject) s, hs, congrArg (pointsMap B S hS _ a) hst⟩

/-- Let `φ : U ⟶ X` be an étale morphism of algebraic spaces over `S`, let `xbar` be a geometric
point of `X`, and let `u` be a point of `U` above its image.  Then `xbar` lifts to a geometric point
of `U` over `u` with values in the same field. -/
@[stacks 05VN]
theorem exists_geometricPoint_lift_of_isEtale
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U)
    (_hX : IsAlgebraicSpace B S hS X)
    (φ : U ⟶ X) (hφ : IsEtale B S hS φ)
    (xbar : GeometricPoint B S hS X)
    (u : points B S hS U)
    (hu : pointsMap B S hS U φ u = xbar.image) :
    ∃ ubar : GeometricPoint B S hS U,
      ubar.LiesOver u ∧
        FieldValuedPoint.map B S hS U φ ubar.val = xbar.val := by
  obtain ⟨s, hs, hsu⟩ := exists_section_lift_of_isEtale hU hφ xbar u hu
  exact ⟨⟨⟨xbar.val.carrier, xbar.val.contained, xbar.val.toBase, s⟩, xbar.property⟩, hsu,
    congrArg (fun v ↦ (⟨xbar.val.carrier, xbar.val.contained, xbar.val.toBase, v⟩ :
      FieldValuedPoint B S hS X)) hs⟩

end Space

end AlgebraicGeometry
