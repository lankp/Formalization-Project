/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GermPropertyAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.Descent.Germ.Local

/-!
# Étale-local properties at a point of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.HasPropertyAtPoint`: the space `F` has the étale-local property `P` of
  germs at `x`: `P` holds at the points over `x` of the étale charts.

## Main results

* `AlgebraicGeometry.Space.chart_germ_property_iff`: an étale-local property of germs holds for one
  étale chart at a point if and only if it holds for another.
* `AlgebraicGeometry.Space.forall_etale_chart_iff_exists_etale_chart`: an étale-local property of
  germs holds for all étale charts at a point if and only if it holds for one.

## References

* [Stacks Project, Tag 04N2](https://stacks.math.columbia.edu/tag/04N2)
* [Stacks Project, Tag 04RC](https://stacks.math.columbia.edu/tag/04RC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- The space `F` has the étale-local property `P` of germs at `x`: `P` holds at the points over `x`
of the étale charts. -/
@[stacks 04RC]
abbrev HasPropertyAtPoint (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (x : points B S hS F)
    (P : GermOfScheme.{u} → Prop) : Prop :=
  ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a ∧
    ∃ p : FieldValuedPoint B S hS (yoneda.obj U),
      pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x ∧
      P ⟨(BigFppfOver.toScheme B S hS).obj U, schemePoint B S hS U p⟩

/-- An étale-local property of germs holds at a point if and only if it holds at its image under an
étale morphism. -/
private theorem etale_local_map (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : BigFppfOver B S hS} (f : U ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj U))
    (P : GermOfScheme.{u} → Prop) (hP : GermOfScheme.IsEtaleLocal P)
    (hf : Etale ((BigFppfOver.toScheme B S hS).map f)) :
    P ⟨(BigFppfOver.toScheme B S hS).obj V,
        schemePoint B S hS V
          (FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map f) p)⟩ ↔
      P ⟨(BigFppfOver.toScheme B S hS).obj U, schemePoint B S hS U p⟩ := by
  let X : GermOfScheme := ⟨(BigFppfOver.toScheme B S hS).obj U, schemePoint B S hS U p⟩
  let Y : GermOfScheme :=
    ⟨(BigFppfOver.toScheme B S hS).obj V,
      schemePoint B S hS V (FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map f) p)⟩
  let r : MorphismOfGerms.Representative X Y :=
    { source := ⊤
      mem_source := by simp
      hom := X.scheme.topIso.hom ≫ (BigFppfOver.toScheme B S hS).map f
      map_point := by rfl }
  have hcomp : Etale (X.scheme.topIso.hom ≫ (BigFppfOver.toScheme B S hS).map f) := by
    have : Etale ((BigFppfOver.toScheme B S hS).map f) := hf
    have : IsIso X.scheme.topIso.hom := X.scheme.topIso.isIso_hom
    have : Etale X.scheme.topIso.hom := inferInstance
    exact Etale.etale_comp _ (f := X.scheme.topIso.hom)
  have hr : Etale r.hom := by simpa [r] using hcomp
  exact hP (MorphismOfGerms.mk r) ⟨r, rfl, hr⟩

section CommonPoint

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F)
  (b : yoneda.obj V ⟶ F) (p : FieldValuedPoint B S hS (yoneda.obj U))
  (q : FieldValuedPoint B S hS (yoneda.obj V))

/-- Points of two charts with the same image in `F` agree in `F` over a common field. -/
private theorem exists_restrict_comp_eq_of_pointsMap_eq
    (hx : pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) =
      pointsMap B S hS (yoneda.obj V) b (q.class B S hS (yoneda.obj V))) :
    ∃ (s : FieldValuedPoint B S hS F)
      (i : s.siteObject B S hS F ⟶ p.siteObject B S hS (yoneda.obj U))
      (j : s.siteObject B S hS F ⟶ q.siteObject B S hS (yoneda.obj V)),
      yoneda.map ((yoneda.obj U).map i.op p.value) ≫ a =
        yoneda.map ((yoneda.obj V).map j.op q.value) ≫ b := by
  rw [pointsMap_class, pointsMap_class] at hx
  obtain ⟨s, ⟨i, hi⟩, ⟨j, hj⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS F
    (FieldValuedPoint.map B S hS (yoneda.obj U) a p)
    (FieldValuedPoint.map B S hS (yoneda.obj V) b q)).mp hx
  change F.map i.op (a.app (Opposite.op (p.siteObject B S hS (yoneda.obj U))) p.value) =
    s.value at hi
  change F.map j.op (b.app (Opposite.op (q.siteObject B S hS (yoneda.obj V))) q.value) =
    s.value at hj
  refine ⟨s, i, j, (yonedaEquiv (X := s.siteObject B S hS F) (F := F)).injective ?_⟩
  rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
  exact ((a.naturality_apply i.op p.value).trans hi).trans
      ((b.naturality_apply j.op q.value).trans hj).symm

/-- Points of two étale charts with the same image in `F` come from a point of a common étale
chart. -/
private theorem exists_common_etale_chart (hF : IsAlgebraicSpace B S hS F)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
    (hx : pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) =
      pointsMap B S hS (yoneda.obj V) b (q.class B S hS (yoneda.obj V))) :
    ∃ (W : BigFppfOver B S hS) (m : W ⟶ U) (n : W ⟶ V)
      (w : FieldValuedPoint B S hS (yoneda.obj W)),
      Etale ((BigFppfOver.toScheme B S hS).map m) ∧
      Etale ((BigFppfOver.toScheme B S hS).map n) ∧
      FieldValuedPoint.Dominates B S hS (yoneda.obj U)
        (FieldValuedPoint.map B S hS (yoneda.obj W) (yoneda.map m) w) p ∧
      FieldValuedPoint.Dominates B S hS (yoneda.obj V)
        (FieldValuedPoint.map B S hS (yoneda.obj W) (yoneda.map n) w) q := by
  let _ : HasBinaryProducts (BigFppfOver B S hS) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have h : yoneda.relativelyRepresentable a :=
    (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := F)).mp
      hF.diagonal_representable a
  obtain ⟨s, i, j, hc⟩ := exists_restrict_comp_eq_of_pointsMap_eq B S hS a b p q hx
  let m : h.pullback b ⟶ U := yoneda.preimage (h.fst b)
  have hm : yoneda.map m = h.fst b := yoneda.map_preimage _
  let t := h.lift _ _ hc
  have htm : t ≫ m = (yoneda.obj U).map i.op p.value := Yoneda.fullyFaithful.map_injective <| by
    rw [Functor.map_comp, hm]
    exact h.lift_fst _ _ hc
  refine ⟨h.pullback b, m, h.snd b, ⟨s.carrier, s.contained, s.toBase, t⟩,
    hb.property a (yoneda.map (h.snd b)) m (by simpa only [hm] using (h.isPullback b).flip),
    ha.property b (yoneda.map m) (h.snd b) (by simpa only [hm] using h.isPullback b),
    ⟨i, htm.symm⟩, ⟨j, (h.lift_snd _ _ hc).symm⟩⟩

end CommonPoint

/-- An étale-local property of germs holds for one étale chart at a point if and only if it holds
for another. -/
theorem chart_germ_property_iff (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {U V : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) b)
    (p : FieldValuedPoint B S hS (yoneda.obj U))
    (q : FieldValuedPoint B S hS (yoneda.obj V))
    (hx : pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) =
      pointsMap B S hS (yoneda.obj V) b (q.class B S hS (yoneda.obj V)))
    (P : GermOfScheme.{u} → Prop) (hP : GermOfScheme.IsEtaleLocal P) :
    P ⟨(BigFppfOver.toScheme B S hS).obj U, schemePoint B S hS U p⟩ ↔
      P ⟨(BigFppfOver.toScheme B S hS).obj V, schemePoint B S hS V q⟩ := by
  obtain ⟨W, m, n, w, hm, hn, hp, hq⟩ := exists_common_etale_chart B S hS a b p q hF ha hb hx
  rw [← schemePoint_eq_of_dominates B S hS U hp, ← schemePoint_eq_of_dominates B S hS V hq]
  exact (etale_local_map B S hS m w P hP hm).trans (etale_local_map B S hS n w P hP hn).symm

/-- An étale-local property of germs holds for all étale charts at a point if and only if it holds
for one. -/
@[stacks 04N2 "equivalence of chart conditions"]
theorem forall_etale_chart_iff_exists_etale_chart (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F)
    (P : GermOfScheme.{u} → Prop) (hP : GermOfScheme.IsEtaleLocal P) :
    (∀ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a →
      ∀ p : FieldValuedPoint B S hS (yoneda.obj U),
        pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x →
        P ⟨(BigFppfOver.toScheme B S hS).obj U, schemePoint B S hS U p⟩) ↔
    (∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a ∧
      ∃ p : FieldValuedPoint B S hS (yoneda.obj U),
        pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x ∧
        P ⟨(BigFppfOver.toScheme B S hS).obj U, schemePoint B S hS U p⟩) := by
  constructor
  · intro hall
    obtain ⟨U, a, hsurj, hetale⟩ := hF.exists_atlas
    obtain ⟨z, hz⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).mp hsurj x
    obtain ⟨p, rfl⟩ := Quot.exists_rep z
    exact ⟨U, a, hetale, p, hz, hall U a hetale p hz⟩
  · rintro ⟨U, a, ha, p, hxp, hPp⟩ V b hb q hxq
    exact (chart_germ_property_iff B S hS hF a b ha hb p q (hxp.trans hxq.symm) P hP).mp hPp

end AlgebraicGeometry.Space

end
