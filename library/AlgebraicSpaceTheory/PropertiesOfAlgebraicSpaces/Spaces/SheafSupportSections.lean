/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafSupportSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The support of a sheaf and the supports of its sections

## Main definitions

* `AlgebraicGeometry.Space.neighborhoodPoint`: the geometric point of the chart of an étale
  neighbourhood.

## Main results

* `AlgebraicGeometry.Space.neighborhoodPoint_image`: the point of `neighborhoodPoint X N` lies over
  that of the geometric point.
* `AlgebraicGeometry.Space.neighborhoodPoint_image_map`: a morphism of étale neighbourhoods is
  compatible with the points of the charts.
* `AlgebraicGeometry.Space.exists_neighborhood_imageInOpen`: every open set of points of the chart
  that contains the point contains the image of a smaller étale neighbourhood.
* `AlgebraicGeometry.Space.germ_eq_zero_iff`: a section has germ zero at a geometric point if and
  only if the point lies in its open zero locus.
* `AlgebraicGeometry.Space.subsingleton_stalkSet_iff`: the stalk at a geometric point is zero if and
  only if every section over every étale neighbourhood is zero near the point.
* `AlgebraicGeometry.Space.supportOfSheaf_eq_iUnion_image_supportOfSection`: the support of a sheaf
  is the union of the images of the supports of its sections.
* `AlgebraicGeometry.Space.supportOfSheaf_subset_of_isLocallySurjective`: if `F ⟶ G` is surjective,
  then the support of `G` lies in that of `F`.

## References

* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

attribute [local instance] pointTopology

/-! ### Geometric representatives of points -/

/-! ### The geometric point carried by a small étale neighbourhood -/

/-- The geometric point of the chart of an étale neighbourhood. -/
noncomputable def neighborhoodPoint {p : GeometricPoint B S hS X}
    (N : SmallEtaleNeighborhood p) :
    GeometricPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj N.chart)) :=
  ⟨{ carrier := p.val.carrier
     contained := p.val.contained
     toBase := p.val.toBase
     value := N.point }, p.property⟩

/-- The point of `neighborhoodPoint X N` lies over that of the geometric point. -/
theorem neighborhoodPoint_image {p : GeometricPoint B S hS X}
    (N : SmallEtaleNeighborhood p) :
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj N.chart))
        N.chart.obj.hom (neighborhoodPoint B S hS X N).image = p.image := by
  rw [pointsMap_class]
  congr 1
  change (⟨p.val.carrier, p.val.contained, p.val.toBase,
    N.chart.obj.hom.app (op p.val.siteObject) N.point⟩ : FieldValuedPoint B S hS X) = p.val
  rw [N.point_comp]

/-- A morphism of étale neighbourhoods is compatible with the points of the charts. -/
theorem neighborhoodPoint_image_map {p : GeometricPoint B S hS X}
    {M N : SmallEtaleNeighborhood p} (f : M ⟶ N) :
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj M.chart))
        (yoneda.map ((SmallEtale.toOver B S hS X).map f.hom))
        (neighborhoodPoint B S hS X M).image =
      (neighborhoodPoint B S hS X N).image := by
  rw [pointsMap_class]
  congr 1
  exact congrArg (fun q ↦ (⟨p.val.carrier, p.val.contained, p.val.toBase, q⟩ :
    FieldValuedPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj N.chart)))) f.point_comp

/-! ### Refining a neighbourhood into an open set of points -/

/-- A point of an open set with values in a field factors through an affine open subset. -/
private theorem exists_affine_factor {K : Type u} [Field K] {X : Scheme.{u}}
    (w : Spec (.of K) ⟶ X) (O : X.Opens) (hw : w (IsLocalRing.closedPoint K) ∈ O) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ X) (q : Spec (.of K) ⟶ Spec R),
      _root_.AlgebraicGeometry.IsOpenImmersion j ∧ Set.range j ⊆ O ∧ q ≫ j = w := by
  obtain ⟨R, j, hj, hrange, hsubset⟩ := Scheme.exists_affine_mem_range_and_range_subset hw
  have : Set.range w ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a (IsLocalRing.closedPoint K)]
  exact ⟨R, j, _root_.AlgebraicGeometry.IsOpenImmersion.lift j w this, hj, hsubset,
    _root_.AlgebraicGeometry.IsOpenImmersion.lift_fac j w this⟩

/-- Every open set of points of the chart that contains the point contains the image of a smaller
étale neighbourhood. -/
theorem exists_neighborhood_imageInOpen {p : GeometricPoint B S hS X}
    (N : SmallEtaleNeighborhood p)
    (W : Set (points B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X).obj N.chart))))
    (hW : IsOpen W) (hp : (neighborhoodPoint B S hS X N).image ∈ W) :
    ∃ (M : SmallEtaleNeighborhood p) (f : M ⟶ N), ImageInOpen B S hS X W f.hom := by
  let T := BigFppfOver.toScheme B S hS
  let A := (SmallEtale.toOver B S hS X).obj N.chart
  let O : (T.obj A).Opens :=
    ⟨pointsToScheme B S hS A '' W,
      (isOpen_pointTopology_yoneda_iff_isOpen_image B S hS A W).1 hW⟩
  have hmem : ∀ z : points B S hS (yoneda.obj A),
      z ∈ W ↔ pointsToScheme B S hS A z ∈ O := fun z ↦
    (injective_pointsToScheme B S hS A).mem_set_image.symm
  obtain ⟨R, j, q, hj, hsubset, hq⟩ := exists_affine_factor (T.map N.point) O
    ((hmem (neighborhoodPoint B S hS X N).image).1 hp)
  let V : BigFppfOver B S hS :=
    Over.mk (ObjectProperty.homMk (j ≫ B.inclusion.map A.hom) :
      (⟨Spec R, Scheme.size_lt_of_isOpenImmersion j A.left.property⟩ : B.Schemes) ⟶ B.obj hS)
  let j' : V ⟶ A := Over.homMk (ObjectProperty.homMk j) (ObjectProperty.hom_ext _ rfl)
  let C : SmallEtale B S hS X := ⟨CostructuredArrow.mk (yoneda.map j' ≫ N.chart.obj.hom),
    etale_comp_of_scheme B S hS j' _ (by rw [show T.map j' = j from rfl]; infer_instance)
      N.chart.property⟩
  let g : C ⟶ N.chart := ObjectProperty.homMk (CostructuredArrow.homMk j' rfl)
  let q' : p.val.siteObject ⟶ V := Over.homMk (ObjectProperty.homMk q) (by
    apply ObjectProperty.hom_ext
    change q ≫ j ≫ B.inclusion.map A.hom = B.inclusion.map p.val.siteObject.hom
    rw [← Category.assoc, hq]
    exact congrArg B.inclusion.map N.point.w)
  have hq' : q' ≫ j' = N.point := Over.OverMorphism.ext (ObjectProperty.hom_ext _ hq)
  refine ⟨⟨C, q', ?_⟩, ⟨g, hq'⟩, fun z ↦ (hmem _).2 ?_⟩
  · change N.chart.obj.hom.app (op p.val.siteObject) (q' ≫ j') = _
    rw [hq']
    exact N.point_comp
  · rw [pointsToScheme_pointsMap_yoneda B S hS ((SmallEtale.toOver B S hS X).map g) z]
    exact hsubset ⟨pointsToScheme B S hS V z, rfl⟩

/-! ### Vanishing of a germ -/

variable (hX : IsAlgebraicSpace B S hS X)

include hX

/-- A section has germ zero at a geometric point if and only if the point lies in its open zero
locus. -/
theorem germ_eq_zero_iff
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    {p : GeometricPoint B S hS X} (N : SmallEtaleNeighborhood p)
    (σ : F.obj.obj (op N.chart)) :
    (SmallEtaleNeighborhood.sections (x := p)
        (F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{v})).ιColimitType (op N) σ =
      (SmallEtaleNeighborhood.sections (x := p)
        (F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{v})).ιColimitType (op N)
          (0 : F.obj.obj (op N.chart)) ↔
      (neighborhoodPoint B S hS X N).image ∈
        (largestOpenZeroLocus B S hS X F N.chart σ).1 := by
  have := isCofiltered_smallEtaleNeighborhood B S hS X hX p
  set D := SmallEtaleNeighborhood.sections (x := p)
    (F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{v})
  have key (M : SmallEtale B S hS X) (f : M ⟶ N.chart) :
      F.obj.map f.op σ = F.obj.map f.op 0 ↔
        ImageInOpen B S hS X (largestOpenZeroLocus B S hS X F N.chart σ).1 f := by
    rw [map_zero]
    exact largestOpenZeroLocus_restrict_iff B S hS X F N.chart σ M f
  refine (Functor.ιColimitType_eq_iff_of_isFiltered' (F := D) σ
    (0 : F.obj.obj (op N.chart))).trans
    ⟨fun ⟨M, f, hf⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hm := (key M.unop.chart f.unop.hom).mp hf (neighborhoodPoint B S hS X M.unop).image
    rwa [neighborhoodPoint_image_map] at hm
  · obtain ⟨M, f, hf⟩ := exists_neighborhood_imageInOpen B S hS X N _
      (largestOpenZeroLocus B S hS X F N.chart σ).2 hp
    exact ⟨op M, f.op, (key M.chart f.hom).mpr hf⟩

/-- The stalk at a geometric point is zero if and only if every section over every étale
neighbourhood is zero near the point. -/
theorem subsingleton_stalkSet_iff
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (p : GeometricPoint B S hS X) :
    Subsingleton (stalkSet p (F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{v})) ↔
      ∀ (N : SmallEtaleNeighborhood p) (σ : F.obj.obj (op N.chart)),
        (neighborhoodPoint B S hS X N).image ∈
          (largestOpenZeroLocus B S hS X F N.chart σ).1 := by
  have := isCofiltered_smallEtaleNeighborhood B S hS X hX p
  set D := SmallEtaleNeighborhood.sections (x := p)
    (F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{v})
  refine ⟨fun h N σ ↦ (germ_eq_zero_iff B S hS X hX F N σ).mp (h.elim _ _),
    fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  have h0 (N : (SmallEtaleNeighborhood p)ᵒᵖ) (σ : F.obj.obj (op N.unop.chart)) :=
    (germ_eq_zero_iff B S hS X hX F N.unop σ).mpr (h N.unop σ)
  obtain ⟨N, σ, rfl⟩ := D.ιColimitType_jointly_surjective a
  obtain ⟨M, τ, rfl⟩ := D.ιColimitType_jointly_surjective b
  rw [h0 N σ, h0 M τ]
  obtain ⟨L, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs N M
  refine (D.ιColimitType_eq_iff_of_isFiltered _ _).mpr ⟨L, f, g, ?_⟩
  change F.obj.map f.unop.hom.op 0 = F.obj.map g.unop.hom.op 0
  simp

/-! ### The support of a sheaf through its sections -/

/-- The support of a sheaf is the union of the images of the supports of its sections. -/
@[stacks 04KB "sheaf_support_sections",
  stacks 04KB "part (4): the support of a sheaf is the union of the section supports"]
theorem supportOfSheaf_eq_iUnion_image_supportOfSection
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}) :
    supportOfSheaf B S hS X F =
      ⋃ U : SmallEtale B S hS X, ⋃ σ : F.obj.obj (op U),
        pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U)) U.obj.hom ''
          supportOfSection B S hS X F U σ := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp, hn⟩
    obtain ⟨N, σ, hσ⟩ : ∃ (N : SmallEtaleNeighborhood p) (σ : F.obj.obj (op N.chart)),
        (neighborhoodPoint B S hS X N).image ∉
          (largestOpenZeroLocus B S hS X F N.chart σ).1 := by
      by_contra h
      push Not at h
      exact hn ((subsingleton_stalkSet_iff B S hS X hX F p).mpr h)
    exact ⟨N.chart, σ, (neighborhoodPoint B S hS X N).image, hσ,
      (neighborhoodPoint_image B S hS X N).trans hp⟩
  · rintro ⟨U, σ, y, hy, rfl⟩
    obtain ⟨r, hr⟩ := exists_geometricRepresentative B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X).obj U)) y
    let p : GeometricPoint B S hS X :=
      ⟨FieldValuedPoint.map B S hS _ U.obj.hom r.val, r.property⟩
    let N : SmallEtaleNeighborhood p := ⟨U, r.val.value, rfl⟩
    refine ⟨p, ?_, ?_⟩
    · change (FieldValuedPoint.map B S hS _ U.obj.hom r.val).class B S hS X =
        pointsMap B S hS _ U.obj.hom y
      rw [← hr]
      exact (pointsMap_class B S hS _ U.obj.hom r.val).symm
    · intro hn
      have hz := (subsingleton_stalkSet_iff B S hS X hX F p).mp hn N σ
      change r.image ∈ (largestOpenZeroLocus B S hS X F U σ).1 at hz
      exact hy (hr ▸ hz)

/-! ### The support of a sheaf under a surjection -/

/-- If `F ⟶ G` is surjective, then the support of `G` lies in that of `F`. -/
@[stacks 04KB "part (5): support along a surjection"]
theorem supportOfSheaf_subset_of_isLocallySurjective
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}} (a : F ⟶ G)
    [Sheaf.IsLocallySurjective a] :
    supportOfSheaf B S hS X G ⊆ supportOfSheaf B S hS X F := by
  intro x hx
  rw [mem_supportOfSheaf_iff_exists] at hx ⊢
  obtain ⟨p, hp, hG⟩ := hx
  have hsurj : Sheaf.IsLocallySurjective ((sheafCompose (SmallEtale.topology B S hS X)
      (CategoryTheory.forget AddCommGrpCat.{v})).map a) := inferInstance
  refine ⟨p, hp, fun hF ↦ hG ⟨fun b c ↦ ?_⟩⟩
  have hs := (surjective_iff_stalkSetMap_surjective B S hS X hX _).1 hsurj p
  obtain ⟨b', rfl⟩ := hs b
  obtain ⟨c', rfl⟩ := hs c
  exact congrArg _ (hF.elim b' c')

end AlgebraicGeometry.Space

end
