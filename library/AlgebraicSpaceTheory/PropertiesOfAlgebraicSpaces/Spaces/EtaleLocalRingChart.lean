/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleLocalRingChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Preliminaries.CommutativeAlgebra.Category.Ring.FilteredColimitComparison
public import SchemeTheory.EtaleCohomology.HenselianRings.EtaleLocalRing
public import SchemeTheory.EtaleCohomology.HenselianRings.SchemeLocalRings
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The étale local ring of an algebraic space and of a chart

## Main definitions

* `AlgebraicGeometry.Space.neighborhoodChartScheme`: the scheme of the chart of an étale
  neighbourhood.
* `AlgebraicGeometry.Space.chartGeometricPoint`: the geometric point of the chart of an étale
  neighbourhood.
* `AlgebraicGeometry.Space.neighborhoodChartMap`: the morphism of schemes of a morphism of étale
  neighbourhoods.
* `AlgebraicGeometry.Space.chartRefinement`: an étale morphism to the chart with a lift of the
  geometric point, as an étale neighbourhood over the given one.
* `AlgebraicGeometry.Space.schemeNeighborhoods`: the étale neighbourhoods of the geometric point of
  the chart, in a big étale site.
* `AlgebraicGeometry.Space.commonNeighborhoodProperty`: the property that the scheme of an étale
  neighbourhood of the chart lies in the big fppf site.
* `AlgebraicGeometry.Space.commonToChart`: the functor from the étale neighbourhoods of the chart in
  both sites to the étale neighbourhoods of the algebraic space.
* `AlgebraicGeometry.Space.spaceSections`: the sections of the structure sheaf of the algebraic
  space over the étale neighbourhoods.
* `AlgebraicGeometry.Space.schemeSections`: the regular functions on the étale neighbourhoods of the
  chart.
* `AlgebraicGeometry.Space.schemeGerm`: the homomorphism from the regular functions on an étale
  neighbourhood to the étale local ring of the chart.
* `AlgebraicGeometry.Space.etaleLocalRingEquivOnCommonNeighborhoods`: the isomorphism of the two
  étale local rings that is compatible with the germs on the étale neighbourhoods in both sites.
* `AlgebraicGeometry.Space.etaleLocalRingEquivChart`: the étale local ring of an algebraic space is
  that of the chart of an étale neighbourhood, compatibly with germs.
* `AlgebraicGeometry.Space.strictHenselizationEquivEtaleLocalRing`: the étale local ring of an
  algebraic space is the strict henselization of the local ring of a chart.

## Main results

* `AlgebraicGeometry.Space.commonToChart_faithful`: the functor `commonToChart` is faithful.
* `AlgebraicGeometry.Space.commonToChart_full`: the functor `commonToChart` is full.
* `AlgebraicGeometry.Space.commonInclusion_initial`: the étale neighbourhoods of the chart in both
  sites are initial in those of the big étale site.
* `AlgebraicGeometry.Space.commonToChart_initial`: the functor `commonToChart` is initial.
* `AlgebraicGeometry.Space.spaceGerms_isColimit`: the étale local ring of the algebraic space is the
  colimit of the sections over the étale neighbourhoods.
* `AlgebraicGeometry.Space.schemeGerms_isColimit`: the étale local ring of the chart is the colimit
  of the regular functions on the étale neighbourhoods.
* `AlgebraicGeometry.Space.commonNeighborhoods_cofiltered`: the étale neighbourhoods of the chart in
  both sites are cofiltered.
* `AlgebraicGeometry.Space.strictHenselizationEquivEtaleLocalRing_germ`: the isomorphism
  `strictHenselizationEquivEtaleLocalRing` is compatible with germs.

## References

* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {x : GeometricPoint B S hS F}

/-- The scheme of the chart of an étale neighbourhood. -/
abbrev neighborhoodChartScheme (V : SmallEtaleNeighborhood x) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj V.chart.obj.left

/-- The geometric point of the chart of an étale neighbourhood. -/
@[implicit_reducible]
noncomputable def chartGeometricPoint
    (V : SmallEtaleNeighborhood x) :
    _root_.AlgebraicGeometry.GeometricPoint (neighborhoodChartScheme V) where
  residueField := x.val.carrier
  field_residueField := x.val.field
  isAlgClosed_residueField := x.property
  hom := (BigFppfOver.toScheme B S hS).map V.point

/-- The morphism of schemes of a morphism of étale neighbourhoods. -/
abbrev neighborhoodChartMap {W V : SmallEtaleNeighborhood x}
    (f : W ⟶ V) : neighborhoodChartScheme W ⟶ neighborhoodChartScheme V :=
  (BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS F).map f.hom)

/-- An étale morphism to the chart with a lift of the geometric point, as an étale neighbourhood
over the given one. -/
@[implicit_reducible]
def chartRefinement
    (V : SmallEtaleNeighborhood x)
    {W : Scheme.{u}} (hW : B.Contains W) (f : W ⟶ neighborhoodChartScheme V) (hf : Etale f)
    (p : (chartGeometricPoint V).source ⟶ W)
    (hp : p ≫ f = (chartGeometricPoint V).hom) :
    Over V := by
  let W' : BigFppfOver B S hS :=
    Over.mk (ObjectProperty.homMk (f ≫ B.inclusion.map V.chart.obj.left.hom) :
      B.obj hW ⟶ B.obj hS)
  let f' : W' ⟶ V.chart.obj.left :=
    Over.homMk (ObjectProperty.homMk f) rfl
  let p' : x.val.siteObject ⟶ W' :=
    Over.homMk (ObjectProperty.homMk p) (by
      apply ObjectProperty.hom_ext
      change p ≫ (f ≫ B.inclusion.map V.chart.obj.left.hom) = _
      rw [← Category.assoc, hp]
      exact congrArg B.inclusion.map (Over.w V.point))
  have hpf : p' ≫ f' = V.point := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact hp
  let N : SmallEtaleNeighborhood x := {
    chart := ⟨CostructuredArrow.mk (yoneda.map f' ≫ V.chart.obj.hom),
      etale_comp_of_scheme B S hS f' V.chart.obj.hom
        hf V.chart.property⟩
    point := p'
    point_comp := by
      change V.chart.obj.hom.app (Opposite.op x.val.siteObject) (p' ≫ f') = _
      rw [hpf]
      exact V.point_comp }
  exact Over.mk (show N ⟶ V from
    ⟨ObjectProperty.homMk (CostructuredArrow.homMk f' rfl), hpf⟩)

/-- The étale neighbourhoods of the geometric point of the chart, in a big étale site. -/
abbrev schemeNeighborhoods
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :=
  (geometricPointFiber E (neighborhoodChartScheme V) hV
    (chartGeometricPoint V)).Elements

/-- The property that the scheme of an étale neighbourhood of the chart lies in the big fppf site.
-/
abbrev commonNeighborhoodProperty
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    ObjectProperty (schemeNeighborhoods V E hV) :=
  fun U ↦ B.Contains ((_root_.AlgebraicGeometry.SmallEtale.toScheme E
    (neighborhoodChartScheme V) hV).obj U.1)

/-- The étale neighbourhood of the algebraic space given by one of the chart in both sites. -/
@[implicit_reducible]
def commonToChartObj (V : SmallEtaleNeighborhood x) (E : BigEtaleSite.{u})
    (hV : E.Contains (neighborhoodChartScheme V))
    (U : (commonNeighborhoodProperty V E hV).FullSubcategory) : Over V :=
  chartRefinement V U.property (E.inclusion.map U.obj.1.obj.hom)
    U.obj.1.property U.obj.2.1 U.obj.2.2

/-- The morphism of étale neighbourhoods of the algebraic space given by one of the chart. -/
@[implicit_reducible]
def commonToChartMap (V : SmallEtaleNeighborhood x) (E : BigEtaleSite.{u})
    (hV : E.Contains (neighborhoodChartScheme V))
    {U T : (commonNeighborhoodProperty V E hV).FullSubcategory} (a : U ⟶ T) :
    (commonToChartObj V E hV U).left ⟶ (commonToChartObj V E hV T).left :=
  ⟨ObjectProperty.homMk (CostructuredArrow.homMk
    (Over.homMk (ObjectProperty.homMk
      ((_root_.AlgebraicGeometry.SmallEtale.toScheme E (neighborhoodChartScheme V) hV).map
        a.hom.1))
      (by
        apply ObjectProperty.hom_ext
        change _ ≫ (_ ≫ _) = _ ≫ _
        rw [← Category.assoc]
        exact congrArg (fun f ↦ f ≫ B.inclusion.map V.chart.obj.left.hom)
          (congrArg E.inclusion.map (Over.w a.hom.1.hom))))
    (by
      change yoneda.map _ ≫ (yoneda.map _ ≫ V.chart.obj.hom) = yoneda.map _ ≫ V.chart.obj.hom
      rw [← Category.assoc, ← Functor.map_comp]
      congr 2
      apply Over.OverMorphism.ext
      apply ObjectProperty.hom_ext
      exact congrArg E.inclusion.map (Over.w a.hom.1.hom))),
    by
      apply Over.OverMorphism.ext
      apply ObjectProperty.hom_ext
      exact congrArg Subtype.val a.hom.2⟩

/-- The functor from the étale neighbourhoods of the chart in both sites to the étale neighbourhoods
of the algebraic space. -/
@[implicit_reducible]
def commonToChart
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (commonNeighborhoodProperty V E hV).FullSubcategory ⥤ Over V where
  obj U := commonToChartObj V E hV U
  map {U T} a := Over.homMk (commonToChartMap V E hV a) (by
    apply SmallEtaleNeighborhood.Hom.ext
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact congrArg E.inclusion.map (Over.w a.hom.1.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `commonToChart` is faithful. -/
instance commonToChart_faithful
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (commonToChart V E hV).Faithful where
  map_injective {U T} a b h := by
    apply ObjectProperty.hom_ext
    apply Functor.Elements.hom_ext
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact congrArg (fun f ↦ neighborhoodChartMap f.left) h

/-- The functor `commonToChart` is full. -/
instance commonToChart_full
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (commonToChart V E hV).Full where
  map_surjective {U T} a := by
    have ha : neighborhoodChartMap a.left ≫ E.inclusion.map T.obj.1.obj.hom =
        E.inclusion.map U.obj.1.obj.hom :=
      congrArg (fun f ↦ neighborhoodChartMap f) (Over.w a)
    refine ⟨ObjectProperty.homMk ⟨ObjectProperty.homMk
      (Over.homMk (ObjectProperty.homMk (neighborhoodChartMap a.left))
        (by
          apply ObjectProperty.hom_ext
          exact ha)), ?_⟩, ?_⟩
    · apply Subtype.ext
      exact congrArg (BigFppfOver.toScheme B S hS).map a.left.point_comp
    · apply Over.OverMorphism.ext
      apply SmallEtaleNeighborhood.Hom.ext
      apply ObjectProperty.hom_ext
      apply CostructuredArrow.hom_ext
      apply Over.OverMorphism.ext
      apply ObjectProperty.hom_ext
      rfl

/-- A geometric point of a scheme factors through an affine open. -/
lemma exists_affine_point_refinement {A W : Scheme.{u}}
    (s : _root_.AlgebraicGeometry.GeometricPoint A) (p : s.source ⟶ W) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ W) (_ : _root_.AlgebraicGeometry.IsOpenImmersion j)
      (q : s.source ⟶ Spec R), q ≫ j = p := by
  obtain ⟨R, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := p.base (default : s.source)) (U := ⊤) (by simp)
  refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j p ?_⟩
  rintro _ ⟨a, rfl⟩
  rwa [Subsingleton.elim a default]

/-- A morphism of étale neighbourhoods is étale on the charts. -/
private theorem etale_neighborhoodChartMap {W V : SmallEtaleNeighborhood x} (f : W ⟶ V) :
    Etale (neighborhoodChartMap f) :=
  etale_of_etale_charts B S hS W.chart.obj.hom V.chart.obj.hom W.chart.property V.chart.property
    f.hom.hom.left (CostructuredArrow.w f.hom.hom)

/-- The étale neighbourhoods of the chart in both sites are initial in those of the big étale site.
-/
instance commonInclusion_initial
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (commonNeighborhoodProperty V E hV).ι.Initial := by
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro U
  obtain ⟨R, j, hj, q, hq⟩ :=
    exists_affine_point_refinement (chartGeometricPoint V) U.2.1
  let f := E.inclusion.map U.1.obj.hom
  have hsize := Scheme.size_le_of_locallyOfFiniteType (j ≫ f)
  have hE : E.Contains (Spec R) := hsize.trans_lt hV
  have hB : B.Contains (Spec R) := hsize.trans_lt V.chart.obj.left.left.property
  let T : _root_.AlgebraicGeometry.SmallEtale E (neighborhoodChartScheme V) hV :=
    ⟨Over.mk (ObjectProperty.homMk (j ≫ f) : E.obj (Spec R) hE ⟶
      E.obj (neighborhoodChartScheme V) hV), (show Etale (j ≫ f) from inferInstance)⟩
  have hqf : q ≫ (j ≫ f) = (chartGeometricPoint V).hom := by
    rw [← Category.assoc, hq]
    exact U.2.2
  exact ⟨⟨Functor.elementsMk _ T ⟨q, hqf⟩, hB⟩, ⟨Functor.Elements.homMk (ObjectProperty.homMk
    (Over.homMk (ObjectProperty.homMk j) rfl)) (Subtype.ext hq)⟩⟩

/-- A morphism of charts over `V` that respects the lifts of the point is a morphism of étale
neighbourhoods over `V`. -/
private theorem nonempty_over_hom {V : SmallEtaleNeighborhood x} {U W : Over V}
    (j : U.left.chart.obj.left ⟶ W.left.chart.obj.left)
    (hj : j ≫ W.hom.hom.hom.left = U.hom.hom.hom.left) (hp : U.left.point ≫ j = W.left.point) :
    Nonempty (U ⟶ W) := by
  have hW : yoneda.map W.hom.hom.hom.left ≫ V.chart.obj.hom = W.left.chart.obj.hom := by simp
  have hU : yoneda.map U.hom.hom.hom.left ≫ V.chart.obj.hom = U.left.chart.obj.hom := by simp
  refine ⟨Over.homMk ⟨ObjectProperty.homMk (CostructuredArrow.homMk j ?_), hp⟩ ?_⟩
  · rw [← hW, ← hU, ← Category.assoc, ← Functor.map_comp, hj]
  · apply SmallEtaleNeighborhood.Hom.ext
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    exact hj

/-- The functor `commonToChart` is initial. -/
theorem commonToChart_initial
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (commonToChart V E hV).Initial := by
  have : IsCofiltered (SmallEtaleNeighborhood x) :=
    isCofiltered_smallEtaleNeighborhood B S hS F hF x
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro W
  let f := neighborhoodChartMap W.hom
  have hf : Etale f := etale_neighborhoodChartMap W.hom
  obtain ⟨R, j, hj, q, hq⟩ := exists_affine_point_refinement
    (chartGeometricPoint V) (chartGeometricPoint W.left).hom
  have hqf : q ≫ j ≫ f = (chartGeometricPoint V).hom := by
    rw [← Category.assoc, hq]
    exact congrArg (BigFppfOver.toScheme B S hS).map W.hom.point_comp
  have hsize := Scheme.size_le_of_locallyOfFiniteType (j ≫ f)
  have hE : E.Contains (Spec R) := hsize.trans_lt hV
  have hB : B.Contains (Spec R) := hsize.trans_lt V.chart.obj.left.left.property
  let T : _root_.AlgebraicGeometry.SmallEtale E (neighborhoodChartScheme V) hV :=
    ⟨Over.mk (ObjectProperty.homMk (j ≫ f) : E.obj (Spec R) hE ⟶
      E.obj (neighborhoodChartScheme V) hV), (show Etale (j ≫ f) from inferInstance)⟩
  let U : (commonNeighborhoodProperty V E hV).FullSubcategory :=
    ⟨Functor.elementsMk _ T ⟨q, hqf⟩, hB⟩
  refine ⟨U, nonempty_over_hom (Over.homMk (ObjectProperty.homMk j) ?_) ?_ ?_⟩
  · apply ObjectProperty.hom_ext
    change j ≫ _ = (j ≫ f) ≫ _
    rw [Category.assoc]
    congr 1
    exact (congrArg B.inclusion.map (Over.w W.hom.hom.hom.left)).symm
  · exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ rfl)
  · exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ hq)

/-- The sections of the structure sheaf of the algebraic space over the étale neighbourhoods. -/
abbrev spaceSections :
    (SmallEtaleNeighborhood x)ᵒᵖ ⥤ CommRingCat.{u} :=
  SmallEtaleNeighborhood.sections (structurePresheaf B S hS F)

/-- The germs of the algebraic space are compatible with restriction. -/
lemma spaceGerm_naturality
    {U W : (SmallEtaleNeighborhood x)ᵒᵖ} (f : U ⟶ W) :
    (etaleLocalRingGerm B S hS F x W).comp (spaceSections.map f).hom =
      etaleLocalRingGerm B S hS F x U := by
  ext a
  exact congrArg (fun g ↦ g.hom (ULift.up a))
    (colimit.w (SmallEtaleNeighborhood.sections
      (liftedStructurePresheaf B S hS F)) f)

/-- The étale local ring of the algebraic space is the colimit of the sections over the étale
neighbourhoods. -/
theorem spaceGerms_isColimit
    (hF : IsAlgebraicSpace B S hS F) :
    (CommRingCat.coconeTypesOfRingHoms spaceSections (etaleLocalRingGerm B S hS F x)
      (fun f ↦ spaceGerm_naturality f)).IsColimit := by
  have : IsCofiltered (SmallEtaleNeighborhood x) :=
    isCofiltered_smallEtaleNeighborhood B S hS F hF x
  let D := SmallEtaleNeighborhood.sections
    (x := x) (liftedStructurePresheaf B S hS F)
  have : FinallySmall.{u + 1} (SmallEtaleNeighborhood x)ᵒᵖ :=
    finallySmall_of_essentiallySmall _
  have : PreservesColimit D (forget CommRingCat.{u + 1}) :=
    preservesColimit_of_finallySmall.{u + 1, u, u + 1} (forget CommRingCat.{u + 1}) D
  exact ((Types.isColimit_iff_coconeTypesIsColimit _).mp
    ⟨isColimitOfPreserves (forget CommRingCat.{u + 1}) (colimit.isColimit D)⟩).precompose
    (G := spaceSections ⋙ forget CommRingCat.{u}) (fun _ ↦ Equiv.ulift.symm) (fun _ ↦ rfl)

/-- The regular functions on the étale neighbourhoods of the chart. -/
abbrev schemeSections
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (schemeNeighborhoods V E hV)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Functor.Elements.π (geometricPointFiber E (neighborhoodChartScheme V) hV
    (chartGeometricPoint V))).op ⋙
    (_root_.AlgebraicGeometry.SmallEtale.toScheme E (neighborhoodChartScheme V) hV).op ⋙ Scheme.Γ

/-- The homomorphism from the regular functions on an étale neighbourhood to the étale local ring of
the chart. -/
abbrev schemeGerm
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V))
    (U : (schemeNeighborhoods V E hV)ᵒᵖ) :
    (schemeSections V E hV).obj U →+*
      _root_.AlgebraicGeometry.etaleLocalRing E (neighborhoodChartScheme V) hV
        (chartGeometricPoint V) :=
  (colimit.ι ((Functor.Elements.π (geometricPointFiber E
      (neighborhoodChartScheme V) hV (chartGeometricPoint V))).op ⋙
      (_root_.AlgebraicGeometry.SmallEtale.structureSheaf E
        (neighborhoodChartScheme V) hV).obj) U).hom

/-- The germs of the chart are compatible with restriction. -/
lemma schemeGerm_naturality
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V))
    {U W : (schemeNeighborhoods V E hV)ᵒᵖ} (f : U ⟶ W) :
    (schemeGerm V E hV W).comp ((schemeSections V E hV).map f).hom =
      schemeGerm V E hV U := by
  ext a
  exact congrArg (fun g ↦ g.hom a) (colimit.w
    ((Functor.Elements.π (geometricPointFiber E
      (neighborhoodChartScheme V) hV (chartGeometricPoint V))).op ⋙
      (_root_.AlgebraicGeometry.SmallEtale.structureSheaf E (neighborhoodChartScheme V) hV).obj) f)

/-- The étale local ring of the chart is the colimit of the regular functions on the étale
neighbourhoods. -/
theorem schemeGerms_isColimit
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    (CommRingCat.coconeTypesOfRingHoms (schemeSections V E hV) (schemeGerm V E hV)
      (fun f ↦ schemeGerm_naturality V E hV f)).IsColimit := by
  let D := (Functor.Elements.π (geometricPointFiber E
    (neighborhoodChartScheme V) hV (chartGeometricPoint V))).op ⋙
      (_root_.AlgebraicGeometry.SmallEtale.structureSheaf E (neighborhoodChartScheme V) hV).obj
  have : PreservesColimit D (forget RingCat.{u}) :=
    preservesColimit_of_finallySmall (forget RingCat.{u}) D
  exact (Types.isColimit_iff_coconeTypesIsColimit _).mp
    ⟨isColimitOfPreserves (forget RingCat.{u}) (colimit.isColimit D)⟩

/-- The étale neighbourhoods of the chart in both sites are cofiltered. -/
instance commonNeighborhoods_cofiltered
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    IsCofiltered (commonNeighborhoodProperty V E hV).FullSubcategory := by
  let L := (commonNeighborhoodProperty V E hV).ι
  apply IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful L
  intro U
  have : IsConnected (CostructuredArrow L U) := Functor.Initial.out U
  obtain ⟨T⟩ := (inferInstance : Nonempty (CostructuredArrow L U))
  exact ⟨T.left, ⟨T.hom⟩⟩

/-- The isomorphism of the two étale local rings that is compatible with the germs on the étale
neighbourhoods in both sites. -/
def etaleLocalRingEquivOnCommonNeighborhoods
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    { e : etaleLocalRing B S hS F x ≃+*
        _root_.AlgebraicGeometry.etaleLocalRing E (neighborhoodChartScheme V) hV
          (chartGeometricPoint V) //
      ∀ (U : (commonNeighborhoodProperty V E hV).FullSubcategoryᵒᵖ)
        (a : (schemeSections V E hV).obj (Opposite.op U.unop.obj)),
        e (etaleLocalRingGerm B S hS F x
          (Opposite.op ((commonToChart V E hV).obj U.unop).left) a) =
          schemeGerm V E hV (Opposite.op U.unop.obj) a } := by
  have : IsCofiltered (SmallEtaleNeighborhood x) :=
    isCofiltered_smallEtaleNeighborhood B S hS F hF x
  have : (commonToChart V E hV).Initial := commonToChart_initial hF V E hV
  let L := ((commonToChart V E hV) ⋙ Over.forget V).op
  let K := (commonNeighborhoodProperty V E hV).ι.op
  exact CommRingCat.ringEquivOfIsColimit (L ⋙ spaceSections)
    (fun U ↦ etaleLocalRingGerm B S hS F x (L.obj U))
    (fun U ↦ schemeGerm V E hV (K.obj U))
    (fun f ↦ spaceGerm_naturality (L.map f))
    (fun f ↦ schemeGerm_naturality V E hV (K.map f))
    ((spaceGerms_isColimit hF).comp_final L)
    ((schemeGerms_isColimit V E hV).comp_final K)

/-- An étale neighbourhood is determined by its scheme, its morphism and its point. -/
lemma boundedNeighborhood_eq
    (E : BigEtaleSite.{u}) (A : Scheme.{u}) (hA : E.Contains A)
    (s : _root_.AlgebraicGeometry.GeometricPoint A)
    (U T : (geometricPointFiber E A hA s).Elements)
    (hs : (_root_.AlgebraicGeometry.SmallEtale.toScheme E A hA).obj U.1 =
      (_root_.AlgebraicGeometry.SmallEtale.toScheme E A hA).obj T.1)
    (hf : HEq (E.inclusion.map U.1.obj.hom) (E.inclusion.map T.1.obj.hom))
    (hp : HEq U.2.1 T.2.1) : U = T := by
  rcases U with @⟨⟨⟨⟨W, hW⟩, ⟨⟨⟩⟩, f⟩, hf'⟩, ⟨p, hp'⟩⟩
  rcases T with @⟨⟨⟨⟨W', hW'⟩, ⟨⟨⟩⟩, f'⟩, hf''⟩, ⟨p', hp''⟩⟩
  dsimp at hs
  subst W'
  obtain rfl : f = f' := by
    apply ObjectProperty.hom_ext
    exact eq_of_heq hf
  obtain rfl : p = p' := eq_of_heq hp
  rfl

/-- The germ of a section does not change under `chartRefinement`. -/
lemma chartRefinement_germ
    (W V : SmallEtaleNeighborhood x) (f : W ⟶ V) (hf : Etale (neighborhoodChartMap f))
    (a : Γ(neighborhoodChartScheme W, ⊤)) :
    etaleLocalRingGerm B S hS F x
      (Opposite.op (chartRefinement V W.chart.obj.left.left.property (neighborhoodChartMap f) hf
        (chartGeometricPoint W).hom
        (congrArg (BigFppfOver.toScheme B S hS).map f.point_comp)).left) a =
      etaleLocalRingGerm B S hS F x (Opposite.op W) a := by
  let Z := chartRefinement V W.chart.obj.left.left.property (neighborhoodChartMap f) hf
    (chartGeometricPoint W).hom
    (congrArg (BigFppfOver.toScheme B S hS).map f.point_comp)
  let j' : Z.left.chart.obj.left ⟶ W.chart.obj.left :=
    Over.homMk (ObjectProperty.homMk (𝟙 (neighborhoodChartScheme W))) (by
      apply ObjectProperty.hom_ext
      change 𝟙 _ ≫ _ = neighborhoodChartMap f ≫ _
      rw [Category.id_comp]
      exact (congrArg B.inclusion.map (Over.w f.hom.hom.left)).symm)
  have hjf : j' ≫ f.hom.hom.left = Z.hom.hom.hom.left := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact Category.id_comp _
  let j : Z.left ⟶ W := ⟨ObjectProperty.homMk (CostructuredArrow.homMk j' (by
      rw [← CostructuredArrow.w f.hom.hom, ← Category.assoc, ← Functor.map_comp, hjf]
      rfl)), by
        apply Over.OverMorphism.ext
        apply ObjectProperty.hom_ext
        exact Category.comp_id _⟩
  have h := DFunLike.congr_fun (spaceGerm_naturality j.op) a
  change etaleLocalRingGerm B S hS F x (Opposite.op Z.left)
    ((Scheme.Hom.appTop (𝟙 (neighborhoodChartScheme W))).hom a) = _ at h
  have hid : (Scheme.Hom.appTop (𝟙 (neighborhoodChartScheme W))).hom a = a := by
    simp
  rwa [hid] at h

/-- The isomorphism `etaleLocalRingEquivOnCommonNeighborhoods` is compatible with the germs on the
étale neighbourhoods over the given one. -/
lemma etaleLocalRingEquivOnCommonNeighborhoods_germ
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V))
    (W : SmallEtaleNeighborhood x) (f : W ⟶ V)
    (U : (schemeNeighborhoods V E hV)ᵒᵖ) (a : Γ(neighborhoodChartScheme W, ⊤))
    (hs : neighborhoodChartScheme W =
      (_root_.AlgebraicGeometry.SmallEtale.toScheme E (neighborhoodChartScheme V) hV).obj U.unop.1)
    (hp : HEq (chartGeometricPoint W).hom U.unop.2.1)
    (hf : HEq (neighborhoodChartMap f) (E.inclusion.map U.unop.1.obj.hom)) :
    (etaleLocalRingEquivOnCommonNeighborhoods hF V E hV).val
      (etaleLocalRingGerm B S hS F x (Opposite.op W) a) =
      schemeGerm V E hV U (show Γ((_root_.AlgebraicGeometry.SmallEtale.toScheme E
        (neighborhoodChartScheme V) hV).obj U.unop.1, ⊤) from hs ▸ a) := by
  have hW : E.Contains (neighborhoodChartScheme W) := hs ▸ U.unop.1.obj.left.property
  have hf' : Etale (neighborhoodChartMap f) := etale_neighborhoodChartMap f
  let T : schemeNeighborhoods V E hV :=
    Functor.elementsMk _ ⟨Over.mk (ObjectProperty.homMk (neighborhoodChartMap f) :
      E.obj (neighborhoodChartScheme W) hW ⟶ E.obj (neighborhoodChartScheme V) hV), hf'⟩
      ⟨(chartGeometricPoint W).hom,
        congrArg (BigFppfOver.toScheme B S hS).map f.point_comp⟩
  obtain rfl : U = Opposite.op T := congrArg Opposite.op (boundedNeighborhood_eq E
    (neighborhoodChartScheme V) hV (chartGeometricPoint V) T U.unop hs hf hp).symm
  let C : (commonNeighborhoodProperty V E hV).FullSubcategory :=
    ⟨T, W.chart.obj.left.left.property⟩
  have h := (etaleLocalRingEquivOnCommonNeighborhoods hF V E hV).property
    (Opposite.op C) a
  change (etaleLocalRingEquivOnCommonNeighborhoods hF V E hV).val
    (etaleLocalRingGerm B S hS F x
      (Opposite.op (chartRefinement V W.chart.obj.left.left.property (neighborhoodChartMap f) hf'
        (chartGeometricPoint W).hom
        (congrArg (BigFppfOver.toScheme B S hS).map f.point_comp)).left) a) =
      schemeGerm V E hV (Opposite.op T) a at h
  rwa [chartRefinement_germ W V f hf'] at h

/-- There is an isomorphism as in `etaleLocalRingEquivChart`. -/
lemma etaleLocalRingEquivChart_nonempty
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    Nonempty { e : etaleLocalRing B S hS F x ≃+*
        _root_.AlgebraicGeometry.etaleLocalRing E (neighborhoodChartScheme V) hV
          (chartGeometricPoint V) //
      (∀ a : Γ(neighborhoodChartScheme V, ⊤),
        e (etaleLocalRingGerm B S hS F x (Opposite.op V) a) =
          structureSheafStalkFromLocalRing E (neighborhoodChartScheme V) hV
            (chartGeometricPoint V)
            ((neighborhoodChartScheme V).presheaf.germ ⊤
              ((chartGeometricPoint V).hom
                (closedPoint (chartGeometricPoint V).residueField)) trivial a)) ∧
      (∀ (W : SmallEtaleNeighborhood x) (f : W ⟶ V)
          (U : (geometricPointFiber E (neighborhoodChartScheme V) hV
            (chartGeometricPoint V)).Elementsᵒᵖ)
          (a : Γ(neighborhoodChartScheme W, ⊤))
          (hs : neighborhoodChartScheme W =
            (_root_.AlgebraicGeometry.SmallEtale.toScheme E
              (neighborhoodChartScheme V) hV).obj U.unop.1)
          (_hp : HEq (chartGeometricPoint W).hom U.unop.2.1)
          (_hf : HEq (neighborhoodChartMap f)
            (E.inclusion.map U.unop.1.obj.hom)),
        e (etaleLocalRingGerm B S hS F x (Opposite.op W) a) =
          (colimit.ι
            ((Functor.Elements.π
              (geometricPointFiber E (neighborhoodChartScheme V) hV
                (chartGeometricPoint V))).op ⋙
              (_root_.AlgebraicGeometry.SmallEtale.structureSheaf E
                (neighborhoodChartScheme V) hV).obj)
            U).hom (show Γ((_root_.AlgebraicGeometry.SmallEtale.toScheme E
              (neighborhoodChartScheme V) hV).obj U.unop.1, ⊤) from hs ▸ a)) } := by
  classical
  refine ⟨⟨(etaleLocalRingEquivOnCommonNeighborhoods hF V E hV).val, fun a ↦ ?_,
    etaleLocalRingEquivOnCommonNeighborhoods_germ hF V E hV⟩⟩
  let U : schemeNeighborhoods V E hV :=
    Functor.elementsMk _ ⟨Over.mk (𝟙 (E.obj (neighborhoodChartScheme V) hV)),
      (show Etale (𝟙 (neighborhoodChartScheme V)) from inferInstance)⟩
      ⟨(chartGeometricPoint V).hom, Category.comp_id _⟩
  rw [etaleLocalRingEquivOnCommonNeighborhoods_germ hF V E hV V (𝟙 V)
    (Opposite.op U) a rfl HEq.rfl HEq.rfl]
  symm
  apply structureSheafStalkFromLocalRing_germ E (neighborhoodChartScheme V) hV
    (chartGeometricPoint V) (Opposite.op U)
  simp only [Functor.comp_obj, Over.forget_obj, ObjectProperty.ι_obj, Over.mk_left, Over.mk_hom,
    ObjectProperty.ι_map, ObjectProperty.FullSubcategory.id_hom, Scheme.Hom.id_base, TopCat.hom_id,
    ContinuousMap.id_apply, Scheme.Hom.stalkMap_id, CommRingCat.hom_id, U]
  exact RingHom.id_apply _

/-- The étale local ring of an algebraic space is that of the chart of an étale neighbourhood,
compatibly with germs. -/
@[stacks 04KF "identification of the two étale stalks"]
noncomputable def etaleLocalRingEquivChart
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V)) :
    { e : etaleLocalRing B S hS F x ≃+*
        _root_.AlgebraicGeometry.etaleLocalRing E (neighborhoodChartScheme V) hV
          (chartGeometricPoint V) //
      (∀ a : Γ(neighborhoodChartScheme V, ⊤),
        e (etaleLocalRingGerm B S hS F x (Opposite.op V) a) =
          structureSheafStalkFromLocalRing E (neighborhoodChartScheme V) hV
            (chartGeometricPoint V)
            ((neighborhoodChartScheme V).presheaf.germ ⊤
              ((chartGeometricPoint V).hom
                (closedPoint (chartGeometricPoint V).residueField)) trivial a)) ∧
      (∀ (W : SmallEtaleNeighborhood x) (f : W ⟶ V)
          (U : (geometricPointFiber E (neighborhoodChartScheme V) hV
            (chartGeometricPoint V)).Elementsᵒᵖ)
          (a : Γ(neighborhoodChartScheme W, ⊤))
          (hs : neighborhoodChartScheme W =
            (_root_.AlgebraicGeometry.SmallEtale.toScheme E
              (neighborhoodChartScheme V) hV).obj U.unop.1)
          (_hp : HEq (chartGeometricPoint W).hom U.unop.2.1)
          (_hf : HEq (neighborhoodChartMap f)
            (E.inclusion.map U.unop.1.obj.hom)),
        e (etaleLocalRingGerm B S hS F x (Opposite.op W) a) =
          (colimit.ι
            ((Functor.Elements.π
              (geometricPointFiber E (neighborhoodChartScheme V) hV
                (chartGeometricPoint V))).op ⋙
              (_root_.AlgebraicGeometry.SmallEtale.structureSheaf E
                (neighborhoodChartScheme V) hV).obj)
            U).hom (show Γ((_root_.AlgebraicGeometry.SmallEtale.toScheme E
              (neighborhoodChartScheme V) hV).obj U.unop.1, ⊤) from hs ▸ a)) } :=
  Classical.choice (etaleLocalRingEquivChart_nonempty hF V E hV)

/-- The étale local ring of an algebraic space is the strict henselization of the local ring of a
chart. -/
@[stacks 04KF "strict-henselization identification"]
noncomputable def strictHenselizationEquivEtaleLocalRing
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V))
    (T : IsLocalRing.HenselizationTower
      ((neighborhoodChartScheme V).presheaf.stalk
        ((chartGeometricPoint V).hom
          (closedPoint (chartGeometricPoint V).residueField)))
      (separableClosure (ResidueField
        ((neighborhoodChartScheme V).presheaf.stalk
          ((chartGeometricPoint V).hom
            (closedPoint (chartGeometricPoint V).residueField))))
        (chartGeometricPoint V).residueField)) :
    T.strictHenselization ≃+* etaleLocalRing B S hS F x :=
  (strictHenselizationEquivEtaleStalk E
    (neighborhoodChartScheme V) hV (chartGeometricPoint V) T).val.trans
    (etaleLocalRingEquivChart hF V E hV).val.symm

/-- The isomorphism `strictHenselizationEquivEtaleLocalRing` is compatible with germs. -/
@[stacks 04KF "compatibility with chart germs"]
theorem strictHenselizationEquivEtaleLocalRing_germ
    (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtaleNeighborhood x)
    (E : BigEtaleSite.{u}) (hV : E.Contains (neighborhoodChartScheme V))
    (T : IsLocalRing.HenselizationTower
      ((neighborhoodChartScheme V).presheaf.stalk
        ((chartGeometricPoint V).hom
          (closedPoint (chartGeometricPoint V).residueField)))
      (separableClosure (ResidueField
        ((neighborhoodChartScheme V).presheaf.stalk
          ((chartGeometricPoint V).hom
            (closedPoint (chartGeometricPoint V).residueField))))
        (chartGeometricPoint V).residueField))
    (a : Γ(neighborhoodChartScheme V, ⊤)) :
    (strictHenselizationEquivEtaleLocalRing hF V E hV T)
      (algebraMap _ T.strictHenselization
        ((neighborhoodChartScheme V).presheaf.germ ⊤
          ((chartGeometricPoint V).hom
            (closedPoint (chartGeometricPoint V).residueField)) trivial a)) =
      etaleLocalRingGerm B S hS F x (Opposite.op V) a := by
  let e := etaleLocalRingEquivChart hF V E hV
  let c := strictHenselizationEquivEtaleStalk E
    (neighborhoodChartScheme V) hV (chartGeometricPoint V) T
  change (c.val.trans e.val.symm)
    (algebraMap _ T.strictHenselization
      ((neighborhoodChartScheme V).presheaf.germ ⊤
        ((chartGeometricPoint V).hom
          (closedPoint (chartGeometricPoint V).residueField)) trivial a)) = _
  rw [RingEquiv.trans_apply, c.property.1]
  exact e.val.symm_apply_eq.mpr (e.property.1 a).symm

end AlgebraicGeometry.Space

end
