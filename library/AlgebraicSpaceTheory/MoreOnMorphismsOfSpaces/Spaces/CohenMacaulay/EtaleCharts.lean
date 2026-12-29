/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohenMacaulay/EtaleCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.CohenMacaulay.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EtaleSiteOfFppfSite
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohen–Macaulay morphisms of algebraic spaces and étale charts of the target

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` whose fibres are locally
Noetherian. Then `f` is Cohen–Macaulay exactly when it is flat and the fibres of its base
change to one, equivalently to every, étale scheme chart of `Y` are Cohen–Macaulay algebraic
spaces.

## Main results

* `AlgebraicGeometry.Space.isCohenMacaulay_isLocal_etale`: Cohen–Macaulayness of schemes is
  local for the étale topology.

## Implementation notes

The fibre of `f` over a field-valued point `p` of `Y` is the presheaf fibre product of `f`
with the morphism `h_{Spec κ} ⟶ Y` carried by `p`, and the Cohen–Macaulay and locally
Noetherian conditions on it are `AlgebraicGeometry.Space.HasEtaleLocalProperty` of Tag 03E6
for the corresponding property of schemes. Cohen–Macaulayness of schemes is local for the
étale topology because it is local for the syntomic topology, Tag 036B, and an étale
morphism is syntomic, Tag 02GQ.

`AlgebraicGeometry.Space.HasLocallyNoetherianFibers` is local Noetherianity of the fibre over
every residue-field point of every étale scheme chart of `Y`. This is the every-chart reading
of the standing hypothesis of the source, which that source states by naming the equivalent
chart and field-valued-point conditions of Tag 0CUW. It is the reading the proof below
consumes, and no case of the equivalence is used.

The fibre condition over a chart point is compared with the ordinary scheme-theoretic fibre
of the chart square by `AlgebraicGeometry.Space.hasEtaleLocalProperty_fiberAt_iff`: given a
surjective étale scheme atlas `a : h_U ⟶ X ×_Y h_V` of the base change, presented over `V` by
a morphism `h : U ⟶ V` of the site, the base change of `a` along the residue field of `v`
is again a surjective étale scheme atlas, of the fibre, and its source is the scheme-theoretic
fibre of `h` at `v` because the canonical functor to schemes preserves fibre products. With
that comparison the three conditions reduce to Tag 045S for the morphism of schemes `h`,
through the chart descriptions of Cohen–Macaulayness of Tag 0E0V already available for a
morphism of represented presheaves.

The criterion at a geometric point is the same chart square read on strict henselizations. The
Stacks text states it under the standing hypothesis that the fibres are locally Noetherian,
but that hypothesis is not used: Noetherianity of the fibre local ring is part of the germ
predicate `AlgebraicGeometry.HasCohenMacaulayFiberLocalRing` of Tag 0E0U rather than an
assumption, so the criterion is stated here without it. The identification of the étale local
rings with the strict henselizations of the chart local rings is Tag 04KF, that the quotient
of a strict henselization by an extended ideal is a strict henselization of the quotient is
Tag 05WS, and that Cohen–Macaulayness of a Noetherian local ring passes to and from its strict
henselization is Tag 06LM. Affineness of the chart of the target is what makes the germs of its
global sections generate its local ring, which is what pins the square of henselizations down;
that is why the chart square is refined to one with affine target chart.

## References

* [Stacks Project, Tag 0E0W](https://stacks.math.columbia.edu/tag/0E0W)
* [Stacks Project, Tag 045S](https://stacks.math.columbia.edu/tag/045S)
* [Stacks Project, Tag 0CUW](https://stacks.math.columbia.edu/tag/0CUW)
* [Stacks Project, Tag 0E0V](https://stacks.math.columbia.edu/tag/0E0V)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05WS](https://stacks.math.columbia.edu/tag/05WS)
* [Stacks Project, Tag 06LM](https://stacks.math.columbia.edu/tag/06LM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Cohen–Macaulayness of schemes is local for the étale topology: it is local for the
syntomic topology by Tag 036B, and an étale morphism is syntomic by Tag 02GQ. -/
instance isCohenMacaulay_isLocal_etale :
    ObjectProperty.IsLocal (fun T : Scheme.{u} => _root_.AlgebraicGeometry.IsCohenMacaulay T)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le (Scheme.precoverage_mono
    (fun _ _ f hf => have := hf; syntomic_of_etale f))

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 200000 in
-- instance search for pullbacks of presheaves on the big fppf site is expensive
/-- Pullbacks of presheaves on the big fppf site of `S`, found once so that later searches
do not repeat the expensive instance search. -/
theorem hasLimit_cospan_presheaf_etaleCharts {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  inferInstance

attribute [local instance high] hasLimit_cospan_presheaf_etaleCharts

/-! ### Comparison of the fibre of a chart square with the scheme-theoretic fibre -/

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Cohen–Macaulayness at a point through the étale local rings

The second half of Tag 0E0W: at a geometric point of the source, Cohen–Macaulayness is
flatness of the homomorphism of étale local rings together with Cohen–Macaulayness of its
local fibre ring. -/

section EtaleLocalRings

open IsLocalRing

/-! ### Compatible pointed étale charts over a morphism -/

/-- Transport of the value of a field-valued point along the equality of site objects induced
by an equality of its images. -/
theorem fieldValuedPoint_map_value_eq
    {A C : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (α : A ⟶ C) (p : FieldValuedPoint B S hS A)
    (q : FieldValuedPoint B S hS C)
    (hsite : Opposite.op p.siteObject = Opposite.op q.siteObject)
    (h : FieldValuedPoint.map B S hS A α p = q) :
    hsite ▸ α.app (Opposite.op p.siteObject) p.value = q.value := by
  have hv : HEq (α.app (Opposite.op p.siteObject) p.value) q.value := by
    cases h
    rfl
  exact eq_of_heq ((eqRec_heq hsite _).trans hv)

/-- The action of a presheaf on an `eqToHom` is transport along the underlying equality. -/
theorem map_eqToHom_eq_cast {C : Type*} [Category C] {A : Cᵒᵖ ⥤ Type u}
    {D E : Cᵒᵖ} (h : D = E) (a : A.obj D) : A.map (eqToHom h) a = h ▸ a := by
  rw [eqToHom_map]
  cases h
  rfl

/-- A geometric point lifts along a surjective étale scheme chart without extending its
field: the lift of the underlying point of Tag 05VN already has the same field of
definition. -/
theorem exists_point_lift (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : GeometricPoint B S hS F)
    {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F)
    (haSurjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (haEtale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a) :
    ∃ p : x.val.siteObject ⟶ U, a.app (Opposite.op x.val.siteObject) p = x.val.value := by
  obtain ⟨z, hz⟩ := (surjective_iff_surjective_pointsMap B S hS F hF U a).mp haSurjective x.image
  obtain ⟨xU, -, hxU⟩ := exists_geometricPoint_lift_of_isEtale B S hS
    (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) hF a
    ((isEtale_iff_presheaf_of_yoneda B S hS a).mpr haEtale) x z hz
  have hsite : Opposite.op xU.val.siteObject = Opposite.op x.val.siteObject :=
    congrArg Opposite.op
      (congrArg (fun w : FieldValuedPoint B S hS F => w.siteObject) hxU)
  refine ⟨(yoneda.obj U).map (eqToHom hsite) xU.val.value, ?_⟩
  calc
    a.app (Opposite.op x.val.siteObject)
          ((yoneda.obj U).map (eqToHom hsite) xU.val.value) =
        F.map (eqToHom hsite) (a.app (Opposite.op xU.val.siteObject) xU.val.value) := by
      simpa only [types_comp_apply] using
        congrArg (fun k => k xU.val.value) (a.naturality (eqToHom hsite))
    _ = x.val.value := (map_eqToHom_eq_cast hsite _).trans
      (fieldValuedPoint_map_value_eq B S hS a xU.val x.val hsite hxU)

/-- A point of a chart of the source, sent to a point of the source, goes to the point of the
target obtained by following the commuting square of charts. -/
private theorem app_comp_eq_of_square {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    {U V W : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (g : U ⟶ V)
    (hcomm : a ≫ f = yoneda.map g ≫ b) (p : W ⟶ U) (z : F.obj (Opposite.op W))
    (hp : a.app (Opposite.op W) p = z) :
    b.app (Opposite.op W) (p ≫ g) = f.app (Opposite.op W) z := by
  have hc := congrArg (fun k : yoneda.obj U ⟶ G => k.app _ p) hcomm
  change f.app _ (a.app _ p) = b.app _ (p ≫ g) at hc
  exact hc.symm.trans (congrArg (f.app _) hp)

/-- Over a morphism of algebraic spaces there is a commuting square of pointed étale scheme
charts at any prescribed geometric point of the source: a surjective étale chart of the target
lifts, by Tag 02X1, to one of the source, and the geometric point lifts to the latter. -/
public theorem exists_compatible_chart_square (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (x : GeometricPoint B S hS X) :
    ∃ (U : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x))
      (g : U.chart.obj.left ⟶ V.chart.obj.left),
      U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom ∧ U.point ≫ g = V.point := by
  obtain ⟨V, b, hbSurjective, hbEtale⟩ := hY.exists_atlas
  obtain ⟨U, a, g, hcomm, haSurjective, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V b hbSurjective hbEtale
  obtain ⟨p, hp⟩ := exists_point_lift B S hS X hX x a haSurjective haEtale
  refine ⟨⟨⟨CostructuredArrow.mk a, haEtale⟩, p, hp⟩,
    ⟨⟨CostructuredArrow.mk b, hbEtale⟩, p ≫ g, ?_⟩, g, hcomm, rfl⟩
  exact app_comp_eq_of_square B S hS f a b g hcomm p _ hp

/-- The square of pointed étale scheme charts can in addition be taken with affine chart of
the target: restrict the chart of the target to an affine open around the image point and the
chart of the source to its preimage. Both restrictions are open immersions, hence étale, so
the restricted charts are again étale charts, and the lift of the geometric point factors
through the restricted chart of the source. -/
theorem exists_compatible_affine_chart_square (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (x : GeometricPoint B S hS X) :
    ∃ (U : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x))
      (g : U.chart.obj.left ⟶ V.chart.obj.left),
      U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom ∧ U.point ≫ g = V.point ∧
      IsAffine (chartScheme V.chart) := by
  obtain ⟨U, V, g, hcomm, hpoint⟩ := exists_compatible_chart_square B S hS hX hY f x
  set C := BigFppfOver.toScheme B S hS with hC
  obtain ⟨W, hW, hv, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := chartScheme V.chart) (x := (C.map V.point) (IsLocalRing.closedPoint x.val.carrier))
    (U := ⊤) trivial
  set Z := (C.map g) ⁻¹ᵁ W with hZ
  set UW : BigFppfOver B S hS :=
    Over.mk (show B.obj (Scheme.size_lt_of_isOpenImmersion Z.ι
      U.chart.obj.left.left.property) ⟶ B.obj hS from ⟨Z.ι ≫ U.chart.obj.left.hom.1⟩) with hUW
  set VW : BigFppfOver B S hS :=
    Over.mk (show B.obj (Scheme.size_lt_of_isOpenImmersion W.ι
      V.chart.obj.left.left.property) ⟶ B.obj hS from ⟨W.ι ≫ V.chart.obj.left.hom.1⟩) with hVW
  set iU : UW ⟶ U.chart.obj.left := Over.homMk ⟨Z.ι⟩ with hiU
  set iV : VW ⟶ V.chart.obj.left := Over.homMk ⟨W.ι⟩ with hiV
  set gW : UW ⟶ VW := Over.homMk ⟨(C.map g) ∣_ W⟩ (by
    apply B.inclusion.map_injective
    change (C.map g ∣_ W) ≫ (W.ι ≫ V.chart.obj.left.hom.1) = Z.ι ≫ U.chart.obj.left.hom.1
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    congr 1
    exact congrArg B.inclusion.map g.w) with hgW
  have hsquare : gW ≫ iV = iU ≫ g :=
    Over.OverMorphism.ext (B.inclusion.map_injective (morphismRestrict_ι (C.map g) W))
  have hrange : Set.range (C.map U.point) ⊆ Set.range Z.ι := by
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨C.map U.point t, ?_⟩, rfl⟩
    change C.map g (C.map U.point t) ∈ W
    rw [← Scheme.Hom.comp_apply, ← C.map_comp, hpoint]
    have ht : t = IsLocalRing.closedPoint x.val.carrier := by
      change (_ : Spec (.of x.val.carrier)) = _
      exact Subsingleton.elim _ _
    rw [ht]
    exact hv
  set q' : x.val.siteObject ⟶ UW :=
    Over.homMk ⟨IsOpenImmersion.lift Z.ι (C.map U.point) hrange⟩ (by
      apply B.inclusion.map_injective
      change IsOpenImmersion.lift Z.ι (C.map U.point) hrange ≫
        (Z.ι ≫ U.chart.obj.left.hom.1) = x.val.toBase
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact congrArg B.inclusion.map U.point.w) with hq'
  have hq : q' ≫ iU = U.point :=
    Over.OverMorphism.ext (B.inclusion.map_injective (IsOpenImmersion.lift_fac _ _ _))
  have haW : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      C).presheaf (yoneda.map iU ≫ U.chart.obj.hom) :=
    etale_comp_of_scheme B S hS iU U.chart.obj.hom (show Etale Z.ι from inferInstance)
      U.chart.property
  have hbW : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      C).presheaf (yoneda.map iV ≫ V.chart.obj.hom) :=
    etale_comp_of_scheme B S hS iV V.chart.obj.hom (show Etale W.ι from inferInstance)
      V.chart.property
  have hcommW : (yoneda.map iU ≫ U.chart.obj.hom) ≫ f =
      yoneda.map gW ≫ (yoneda.map iV ≫ V.chart.obj.hom) := by
    rw [Category.assoc, hcomm, ← Category.assoc, ← yoneda.map_comp, ← hsquare,
      yoneda.map_comp, Category.assoc]
  have hqa : (yoneda.map iU ≫ U.chart.obj.hom).app (Opposite.op x.val.siteObject) q' =
      x.val.value := by
    change U.chart.obj.hom.app _ (q' ≫ iU) = x.val.value
    rw [hq]
    exact U.point_comp
  refine ⟨⟨⟨CostructuredArrow.mk (yoneda.map iU ≫ U.chart.obj.hom), haW⟩, q', hqa⟩,
    ⟨⟨CostructuredArrow.mk (yoneda.map iV ≫ V.chart.obj.hom), hbW⟩, q' ≫ gW, ?_⟩,
    gW, hcommW, rfl, hW⟩
  exact app_comp_eq_of_square B S hS f _ _ gW hcommW q' _ hqa

end EtaleLocalRings

end AlgebraicGeometry.Space

end
