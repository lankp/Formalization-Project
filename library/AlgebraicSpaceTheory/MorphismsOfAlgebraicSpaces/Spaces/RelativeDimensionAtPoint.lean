/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDimensionAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import SchemeTheory.Descent.Germ.TranscendenceDegree
public import SchemeTheory.Descent.Germs.FiberDimension

/-!
# Relative dimension at a point

Three invariants of a morphism `f : X ⟶ Y` of algebraic spaces at a point `x` of `X`, read on étale
charts.

## Main definitions

* `AlgebraicGeometry.Space.HasFiberLocalRingDimension`: the dimension of the local ring of the fibre
  at `x`.
* `AlgebraicGeometry.Space.HasRelativeDimensionAt`: the dimension of the fibre at `x`.
* `AlgebraicGeometry.Space.HasTranscendenceDegreeAt`: the transcendence degree of `x` over its
  image.

## Main results

* `AlgebraicGeometry.Space.exists_compatible_etale_charts_comp`: étale charts of `X ⟶ Y ⟶ Z` on
  which the relative dimensions and transcendence degrees of both morphisms and of the composite are
  read.

## References

* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 04NM.** The local ring of the fibre of `f` at `x` has dimension `d`. -/
@[stacks 04NM "local_ring_fibre_dimension"]
abbrev HasFiberLocalRingDimension (d : ℕ∞) (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hF : IsAlgebraicSpace B S hS F) (_hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (x : points B S hS F) : Prop :=
  HoldsOnEveryEtaleChartAtPoint B S hS
    (@_root_.AlgebraicGeometry.HasFiberLocalRingDimension.{u} d) f x

/-- **Stacks 04NM.** The fibre of `f` has dimension `d` at `x`. -/
@[stacks 04NM "relative_dimension_at_point"]
abbrev HasRelativeDimensionAt (d : ℕ∞) (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (x : points B S hS F) : Prop :=
  HoldsOnEveryEtaleChartAtPoint B S hS (@HasFiberDimensionAt.{u} d) f x

/-- **Stacks 04NM.** The transcendence degree of `x` over its image under `f` is `r`. -/
@[stacks 04NM "transcendence_degree"]
abbrev HasTranscendenceDegreeAt (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) (x : points B S hS F) (r : ℕ∞) :
    Prop :=
  HoldsOnEveryEtaleChartAtPoint B S hS
    (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} r) f x

/-- A property of germs which is étale local on the source and the target may be read at `x` on an
étale chart with a point `u` over `x`. -/
private theorem holdsOnEveryEtaleChartAtPoint_iff_yoneda_map {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop}
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G} {x : points B S hS F} {U V : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {α : U ⟶ V}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : a ≫ f = yoneda.map α ≫ b) {u : points B S hS (yoneda.obj U)}
    (hu : pointsMap B S hS (yoneda.obj U) a u = x) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q f x ↔
      HoldsOnEveryEtaleChartAtPoint B S hS Q (yoneda.map α) u := by
  obtain ⟨p, hp⟩ := Quot.exists_rep u
  exact holdsOnEveryEtaleChartAtPoint_iff_chartMap B S hS Q hQ hF hG f x a b α ha hb hcomm u p hp hu

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces and `x` a point of `X`. There
are surjective étale charts `U ⟶ V ⟶ W` of `X ⟶ Y ⟶ Z` and a point `u` of `U` over `x` such that the
relative dimensions and the transcendence degrees of `f`, `g` and `f ≫ g` at `x` and its image are
those of the charts at `u` and its image. -/
theorem exists_compatible_etale_charts_comp
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : points B S hS X) :
    ∃ (U V W : BigFppfOver B S hS)
      (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (c : yoneda.obj W ⟶ Z)
      (α : U ⟶ V) (β : V ⟶ W)
      (u : points B S hS (yoneda.obj U)) (v : points B S hS (yoneda.obj V))
      (w : points B S hS (yoneda.obj W)),
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      yoneda.map α ≫ b = a ≫ f ∧
      yoneda.map β ≫ c = b ≫ g ∧
      pointsMap B S hS (yoneda.obj U) a u = x ∧
      pointsMap B S hS (yoneda.obj U) (yoneda.map α) u = v ∧
      pointsMap B S hS (yoneda.obj V) (yoneda.map β) v = w ∧
      pointsMap B S hS (yoneda.obj V) b v = pointsMap B S hS X f x ∧
      pointsMap B S hS (yoneda.obj W) c w = pointsMap B S hS X (f ≫ g) x ∧
      (∀ d : ℕ∞, HasRelativeDimensionAt d B S hS f x ↔
        HasRelativeDimensionAt d B S hS (yoneda.map α) u) ∧
      (∀ d : ℕ∞, HasRelativeDimensionAt d B S hS g (pointsMap B S hS X f x) ↔
        HasRelativeDimensionAt d B S hS (yoneda.map β) v) ∧
      (∀ d : ℕ∞, HasRelativeDimensionAt d B S hS (f ≫ g) x ↔
        HasRelativeDimensionAt d B S hS (yoneda.map (α ≫ β)) u) ∧
      (∀ r : ℕ∞, HasTranscendenceDegreeAt B S hS f x r ↔
        HasTranscendenceDegreeAt B S hS (yoneda.map α) u r) ∧
      (∀ r : ℕ∞, HasTranscendenceDegreeAt B S hS g (pointsMap B S hS X f x) r ↔
        HasTranscendenceDegreeAt B S hS (yoneda.map β) v r) ∧
      (∀ r : ℕ∞, HasTranscendenceDegreeAt B S hS (f ≫ g) x r ↔
        HasTranscendenceDegreeAt B S hS (yoneda.map (α ≫ β)) u r) := by
  obtain ⟨W, c, hcSurj, hcEtale⟩ := hZ.exists_atlas
  obtain ⟨V, b, β, hcommG, hbSurj, hbEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hY hZ g W c hcSurj hcEtale
  obtain ⟨U, a, α, hcommF, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V b hbSurj hbEtale
  obtain ⟨u, hu⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp haSurj x
  have hv : pointsMap B S hS _ b (pointsMap B S hS _ (yoneda.map α) u) =
      pointsMap B S hS X f x := by
    rw [← pointsMap_comp_apply, ← hcommF, pointsMap_comp_apply, hu]
  have hw : pointsMap B S hS _ c (pointsMap B S hS _ (yoneda.map β)
      (pointsMap B S hS _ (yoneda.map α) u)) = pointsMap B S hS X (f ≫ g) x := by
    rw [← pointsMap_comp_apply, ← hcommG, pointsMap_comp_apply, hv, pointsMap_comp_apply]
  have hcomp : a ≫ f ≫ g = yoneda.map (α ≫ β) ≫ c := by
    rw [← Category.assoc, hcommF, Category.assoc, hcommG, Functor.map_comp, Category.assoc]
  have hdim := fiberDimensionAt_isEtaleLocalOnSourceAndTarget.{u}
  have htr := MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget.{u}
  exact ⟨U, V, W, a, b, c, α, β, u, _, _, haSurj, haEtale, hbSurj, hbEtale, hcSurj, hcEtale,
    hcommF.symm, hcommG.symm, hu, rfl, rfl, hv, hw,
    fun d ↦ holdsOnEveryEtaleChartAtPoint_iff_yoneda_map (hdim d) hX hY haEtale hbEtale hcommF hu,
    fun d ↦ holdsOnEveryEtaleChartAtPoint_iff_yoneda_map (hdim d) hY hZ hbEtale hcEtale hcommG hv,
    fun d ↦ holdsOnEveryEtaleChartAtPoint_iff_yoneda_map (hdim d) hX hZ haEtale hcEtale hcomp hu,
    fun r ↦ holdsOnEveryEtaleChartAtPoint_iff_yoneda_map (htr r) hX hY haEtale hbEtale hcommF hu,
    fun r ↦ holdsOnEveryEtaleChartAtPoint_iff_yoneda_map (htr r) hY hZ hbEtale hcEtale hcommG hv,
    fun r ↦ holdsOnEveryEtaleChartAtPoint_iff_yoneda_map (htr r) hX hZ haEtale hcEtale hcomp hu⟩

end AlgebraicGeometry.Space

end
