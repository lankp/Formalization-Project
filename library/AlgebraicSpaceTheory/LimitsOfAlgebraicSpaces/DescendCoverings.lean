/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendCoverings.lean
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendCoveringsSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; merged from the files above and
reduced to the declarations that this library needs; names, documentation, imports and proofs
revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Coverings descend along a limit of algebraic spaces

Let `X` be the limit of a cofiltered system `D` of quasi-compact algebraic spaces over `S` with
affine transition morphisms. If the inverse image in `|X|` of an open subset of `|D i₀|` is `|X|`,
then its inverse image in some later stage is the whole of that stage.

## Main results

* `AlgebraicGeometry.Space.exists_stage_preimage_eq_univ_of_siteContainsBaseChangeLimits`: [Stacks
  Project, Tag 01Z4] (3) for algebraic spaces, under the site convention. If an open subset `V` of
  the points of a stage `D i₀` has inverse image all of `|limit D|`, then its inverse image in some
  later stage is everything.

## References

* [Stacks Project, Tag 01Z4](https://stacks.math.columbia.edu/tag/01Z4)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The map on points induced by the identity is the identity, on points. -/
theorem pointsMap_id_apply (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (x : points B S hS F) :
    pointsMap B S hS F (𝟙 F) x = x :=
  congrFun (pointsMap_id B S hS F) x

/-! ### Points of a represented presheaf -/

/-- `schemePointsHomeomorph` is compatible with the maps that a morphism of the site induces on
points. -/
theorem schemePointsHomeomorph_symm_toScheme_map {U U' : BigFppfOver B S hS} (φ : U ⟶ U')
    (y : (BigFppfOver.toScheme B S hS).obj U) :
    (schemePointsHomeomorph B S hS U').symm ((BigFppfOver.toScheme B S hS).map φ y) =
      pointsMap B S hS (yoneda.obj U) (yoneda.map φ)
        ((schemePointsHomeomorph B S hS U).symm y) := by
  rw [Homeomorph.symm_apply_eq]
  simp only [schemePointsHomeomorph_apply]
  rw [pointsToScheme_pointsMap_yoneda B S hS φ]
  congr 1
  exact ((schemePointsHomeomorph B S hS U).apply_symm_apply y).symm

/-! ### Descending a covering -/

/-- The projections of the charts to the stages are compatible with the transition morphisms. -/
private theorem AffineChartSystem.map_comp_stageMap {I : Type u} [Category.{u} I] {i₀ : I}
    {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
    {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}
    (C : AffineChartSystem B S hS i₀ D U₀ f₀) {j k : Over i₀} (g : j ⟶ k) :
    yoneda.map (C.siteDiagram.map g) ≫ C.stageMap k = C.stageMap j ≫ D.map g.left := by
  have h : yoneda.map (C.siteDiagram.map g) ≫ C.iso.hom.app k =
      C.iso.hom.app j ≫ (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g := C.iso.hom.naturality g
  simp only [AffineChartSystem.stageMap, ← Category.assoc, h]
  rw [Category.assoc, Category.assoc, stageBaseChangeDiagram_map_comp_fst]

/-- An open subset of the points of a presheaf represented by `U` corresponds to an open `W` of the
scheme `U`; a morphism `U' ⟶ U` has image in one if and only if it has image in the other. -/
private theorem exists_opens_forall_preimage_eq_top_iff (U : BigFppfOver B S hS)
    {V : Set (points B S hS (yoneda.obj U))} (hV : IsOpen V) :
    ∃ W : ((BigFppfOver.toScheme B S hS).obj U).Opens, ∀ {U' : BigFppfOver B S hS} (φ : U' ⟶ U),
      (BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ W = ⊤ ↔
        pointsMap B S hS (yoneda.obj U') (yoneda.map φ) ⁻¹' V = Set.univ := by
  let W : ((BigFppfOver.toScheme B S hS).obj U).Opens :=
    ⟨(schemePointsHomeomorph B S hS U).symm ⁻¹' V,
      hV.preimage (schemePointsHomeomorph B S hS U).symm.continuous⟩
  refine ⟨W, fun {U'} φ ↦ ?_⟩
  have key (y : (BigFppfOver.toScheme B S hS).obj U') : y ∈ (BigFppfOver.toScheme B S hS).map φ ⁻¹ᵁ
    W ↔
      pointsMap B S hS (yoneda.obj U') (yoneda.map φ) ((schemePointsHomeomorph B S hS U').symm y) ∈
        V :=
    iff_of_eq (congrArg (· ∈ V) (schemePointsHomeomorph_symm_toScheme_map B S hS φ y))
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun h ↦ TopologicalSpace.Opens.ext
    (Set.eq_univ_of_forall fun y ↦ (key y).2 (Set.eq_univ_iff_forall.1 h _))⟩
  have hx := (key (schemePointsHomeomorph B S hS U' x)).1 (h ▸ trivial)
  rwa [Homeomorph.symm_apply_apply] at hx

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- [Stacks Project, Tag 01Z4] (3) for algebraic spaces, under the site convention. If an open
subset `V` of the points of a stage `D i₀` has inverse image all of `|limit D|`, then its inverse
image in some later stage is everything. -/
theorem exists_stage_preimage_eq_univ_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hCompact : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (i₀ : I) {V : Set (points B S hS (D.obj i₀))} (hV : IsOpen V)
    (hlim : pointsMap B S hS (limit D) (limit.π D i₀) ⁻¹' V = Set.univ) :
    ∃ (j : I) (g : j ⟶ i₀), pointsMap B S hS (D.obj j) (D.map g) ⁻¹' V = Set.univ := by
  obtain ⟨V₀, f₀, hV₀, hf₀, -⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS (D.obj i₀)
      (hD i₀)).mp (hCompact i₀)
  have hsurj := (presheafSurjective_iff_isSurjective_yoneda B S hS (D.obj i₀) (hD i₀) V₀ f₀).mp hf₀
  let C := affineChartSystem B S hS i₀ D ⟨V₀, hV₀⟩ f₀ hAffine
  let L := C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hconv)
  have : ∀ j, IsAffine (C.schemeDiagram.obj j) := C.isAffine_obj
  have : ∀ j, CompactSpace (C.schemeDiagram.obj j) := fun _ ↦ inferInstance
  have {j k : Over i₀} (g : j ⟶ k) :
      _root_.AlgebraicGeometry.IsAffineHom (C.schemeDiagram.map g) := C.isAffineHom_map g
  let o₀ : Over i₀ := Over.mk (𝟙 i₀)
  obtain ⟨W, hW⟩ := exists_opens_forall_preimage_eq_top_iff B S hS (C.siteDiagram.obj o₀)
    (hV.preimage (continuous_pointsMap B S hS (C.stageMap o₀)))
  have hL : pointsMap B S hS _ (yoneda.map (L.cone.π.app o₀)) ⁻¹'
      (pointsMap B S hS _ (C.stageMap o₀) ⁻¹' V) = Set.univ := by
    rw [← Set.preimage_comp, ← pointsMap_comp, ← L.toLimit_comp_limitπ o₀, pointsMap_comp,
      Set.preimage_comp]
    exact (congrArg _ hlim).trans Set.preimage_univ
  obtain ⟨j, g, hj⟩ := exists_map_eq_top' C.schemeDiagram
    ((BigFppfOver.toScheme B S hS).mapCone L.cone) L.schemeIsLimit W ((hW _).2 hL)
  refine ⟨j.left, g.left, Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsurj (pointsMap B S hS (D.obj j.left) (D.map j.hom) x)
  obtain ⟨w, rfl, -⟩ := exists_points_of_isPullback B S hS (C.isPullback j) x y hy.symm
  have h := Set.eq_univ_iff_forall.1 ((hW _).1 hj) w
  rwa [← Set.preimage_comp, ← pointsMap_comp, C.map_comp_stageMap, pointsMap_comp,
    Set.preimage_comp] at h

end AlgebraicGeometry.Space

end
