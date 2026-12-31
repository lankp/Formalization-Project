/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDimensionChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a lemma that stands in another
module removed; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint

/-!
# The relative dimension on one étale chart

The relative dimension of a morphism of algebraic spaces at a point is the dimension of the fibre of
the morphism of schemes on one étale chart.

## Main definitions

* `AlgebraicGeometry.Space.EtaleChartAtPoint.ofFieldValuedPoint`: the chart at a point given by a
  field-valued point of a chart.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square`: the dimension of the fibre is
  étale local on the source and the target.
* `AlgebraicGeometry.hasFiberDimensionAt_iff_of_rep`,
  `AlgebraicGeometry.hasFiberDimensionAt_ofSchemeHom_iff`: the dimension of the fibre of a germ, on
  a representative.
* `AlgebraicGeometry.Space.hasRelativeDimensionAt_iff_of_chart`,
  `AlgebraicGeometry.Space.hasRelativeDimensionAt_pointsMap_iff`: the relative dimension on one
  chart.

## References

* [Stacks Project, Tag 04N4](https://stacks.math.columbia.edu/tag/04N4)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 04NI](https://stacks.math.columbia.edu/tag/04NI)
* [Stacks Project, Tag 04NL](https://stacks.math.columbia.edu/tag/04NL)
* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Precomposing with an étale morphism does not change the local dimension of the fibre. -/
private theorem topologicalKrullDimAt_fiber_comp_etale {U' U V : Scheme.{u}} (g' : U' ⟶ U)
    (f : U ⟶ V) [Etale g'] (x' : U') :
    topologicalKrullDimAt ((g' ≫ f).fiber ((g' ≫ f) x')) ((g' ≫ f).asFiber x') =
      topologicalKrullDimAt (f.fiber (f (g' x'))) (f.asFiber (g' x')) :=
  topologicalKrullDimAt_fiber_eq_of_etale_square (g' ≫ f) g' (𝟙 V) f (by simp) x'

namespace MorphismOfGerms

/-- Two representatives which agree near the distinguished point have fibres of the same dimension
there. -/
theorem topologicalKrullDimAt_fiber_eq_of_agreeNear {X Y : GermOfScheme.{u}}
    (r s : Representative X Y) (hrs : r.AgreeNear s) :
    topologicalKrullDimAt (r.hom.fiber (r.hom ⟨X.point, r.mem_source⟩))
        (r.hom.asFiber ⟨X.point, r.mem_source⟩) =
      topologicalKrullDimAt (s.hom.fiber (s.hom ⟨X.point, s.mem_source⟩))
        (s.hom.asFiber ⟨X.point, s.mem_source⟩) := by
  obtain ⟨W, hxW, hWr, hWs, heq⟩ := hrs
  have key (t : Representative X Y) (hWt : W ≤ t.source) :
      topologicalKrullDimAt
          (((X.scheme.homOfLE hWt ≫ t.hom).fiber
            ((X.scheme.homOfLE hWt ≫ t.hom) ⟨X.point, hxW⟩)))
          ((X.scheme.homOfLE hWt ≫ t.hom).asFiber ⟨X.point, hxW⟩) =
        topologicalKrullDimAt (t.hom.fiber (t.hom ⟨X.point, t.mem_source⟩))
          (t.hom.asFiber ⟨X.point, t.mem_source⟩) := by
    have hetale : Etale (X.scheme.homOfLE hWt) :=
      HasRingHomProperty.of_isOpenImmersion RingHom.Etale.containsIdentities
    have hpt : X.scheme.homOfLE hWt ⟨X.point, hxW⟩ = ⟨X.point, t.mem_source⟩ :=
      Subtype.ext (by simp)
    rw [topologicalKrullDimAt_fiber_comp_etale (X.scheme.homOfLE hWt) t.hom ⟨X.point, hxW⟩, hpt]
  rw [← key r hWr, ← key s hWs, heq]

end MorphismOfGerms

/-- The fibre of a germ of a morphism has dimension `d` at the distinguished point if and only if
this holds for a given representative. -/
theorem hasFiberDimensionAt_iff_of_rep {X Y : GermOfScheme.{u}} (d : ℕ∞)
    {f : MorphismOfGerms X Y} (r : MorphismOfGerms.Representative X Y)
    (hr : MorphismOfGerms.mk r = f) :
    HasFiberDimensionAt d f ↔
      topologicalKrullDimAt (r.hom.fiber (r.hom ⟨X.point, r.mem_source⟩))
        (r.hom.asFiber ⟨X.point, r.mem_source⟩) = (d : WithBot ℕ∞) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ⟨r, hr, hd⟩⟩
  obtain ⟨s, hs, hsd⟩ := hd
  exact (MorphismOfGerms.topologicalKrullDimAt_fiber_eq_of_agreeNear s r
    (MorphismOfGerms.mk_eq_mk_iff.mp (hs.trans hr.symm))).symm.trans hsd

/-- The fibre of the germ of `f` at `x` has dimension `d` if and only if the fibre of `f` has
dimension `d` at `x`. -/
theorem hasFiberDimensionAt_ofSchemeHom_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (d : ℕ∞) :
    HasFiberDimensionAt d (MorphismOfGerms.ofSchemeHom f x) ↔
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (d : WithBot ℕ∞) := by
  have hpt : X.topIso.hom (⟨x, by simp⟩ : (⊤ : X.Opens)) = x := by simp
  have hrep : MorphismOfGerms.mk
      ({ source := ⊤
         mem_source := by simp
         hom := X.topIso.hom ≫ f
         map_point := rfl } :
        MorphismOfGerms.Representative ⟨X, x⟩ ⟨Y, f x⟩) =
      MorphismOfGerms.ofSchemeHom f x := rfl
  rw [hasFiberDimensionAt_iff_of_rep d _ hrep,
    topologicalKrullDimAt_fiber_comp_etale X.topIso.hom f (⟨x, by simp⟩ : (⊤ : X.Opens)), hpt]

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The étale chart at the image of a field-valued point `p` of `U`, for a commutative square of
étale charts `U ⟶ V`. -/
noncomputable def EtaleChartAtPoint.ofFieldValuedPoint (f : F ⟶ G)
    (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : yoneda.map h ≫ b = a ≫ f)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    EtaleChartAtPoint B S hS f
      (pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U))) where
  U := U
  V := V
  a := a
  b := b
  h := h
  a_etale := ha
  b_etale := hb
  comm := hcomm
  representative := p
  point := IsLocalRing.closedPoint p.carrier
  maps_to := rfl

/-- The point of the chart `ofFieldValuedPoint` is the point of the scheme `U` below `p`. -/
theorem EtaleChartAtPoint.sourcePoint_ofFieldValuedPoint (f : F ⟶ G)
    (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : yoneda.map h ≫ b = a ≫ f)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    (EtaleChartAtPoint.ofFieldValuedPoint B S hS f U V a b h ha hb hcomm p).sourcePoint
        B S hS = schemePoint B S hS U p :=
  rfl

/-- **Stacks 04NM**, on one chart. The morphism `f` has relative dimension `d` at `x` if and only if
the fibre of a chart at `x` has dimension `d` at the point of the chart. -/
theorem hasRelativeDimensionAt_iff_of_chart (d : ℕ∞) (f : F ⟶ G) (x : points B S hS F)
    (c : EtaleChartAtPoint B S hS f x) :
    HasRelativeDimensionAt d B S hS f x ↔
      topologicalKrullDimAt
          (((BigFppfOver.toScheme B S hS).map c.h).fiber
            ((BigFppfOver.toScheme B S hS).map c.h (c.sourcePoint B S hS)))
          (((BigFppfOver.toScheme B S hS).map c.h).asFiber (c.sourcePoint B S hS)) =
        (d : WithBot ℕ∞) := by
  rw [← hasFiberDimensionAt_ofSchemeHom_iff
    ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS) d]
  exact ⟨fun hall ↦ hall c, fun hc d' ↦
    (chart_property_iff_of_pointedCharts B S hS (@HasFiberDimensionAt.{u} d)
      (fiberDimensionAt_isEtaleLocalOnSourceAndTarget d) f x c d').mp hc⟩

/-- **Stacks 04NM**, at a point of a chart. The morphism `f` has relative dimension `d` at the image
of `u ∈ U` if and only if the fibre of the chart `U ⟶ V` has dimension `d` at `u`. -/
theorem hasRelativeDimensionAt_pointsMap_iff (d : ℕ∞) (f : F ⟶ G)
    (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : yoneda.map h ≫ b = a ≫ f)
    (u : (BigFppfOver.toScheme B S hS).obj U) :
    HasRelativeDimensionAt d B S hS f
        (pointsMap B S hS (yoneda.obj U) a ((pointsEquivScheme B S hS U).symm u)) ↔
      topologicalKrullDimAt
          (((BigFppfOver.toScheme B S hS).map h).fiber
            ((BigFppfOver.toScheme B S hS).map h u))
          (((BigFppfOver.toScheme B S hS).map h).asFiber u) = (d : WithBot ℕ∞) := by
  obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS U u
  have hclass : (pointsEquivScheme B S hS U).symm u = p.class B S hS (yoneda.obj U) :=
    (pointsEquivScheme B S hS U).symm_apply_eq.mpr hp.symm
  rw [hclass, hasRelativeDimensionAt_iff_of_chart B S hS d f _
    (EtaleChartAtPoint.ofFieldValuedPoint B S hS f U V a b h ha hb hcomm p),
    EtaleChartAtPoint.sourcePoint_ofFieldValuedPoint, hp]
  exact Iff.rfl

end Space

end AlgebraicGeometry

end
