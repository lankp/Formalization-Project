/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/PointTopology.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DirectedComapNhds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; two files joined and revised.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints

/-!
# The topology on the points of a limit of algebraic spaces

Let `D` be a cofiltered inverse system of algebraic spaces over `S` with affine transition
morphisms.  The topology of `|lim D|` is the coarsest one for which the projections to the `|D i|`
are continuous.

## Main results

* `AlgebraicGeometry.Space.pointTopology_limit_of_siteContainsBaseChangeLimits`: the topology of
  `|lim D|` when the limits of the affine charts lie in the site.
* `AlgebraicGeometry.Space.pointTopology_limit_of_isSiteSmall`: the same for a system indexed by a
  category that is small for the site.
* `AlgebraicGeometry.Space.directedGE_comap_nhds_limitπ`: the inverse images in `|lim D|` of the
  neighbourhood filters of the images of a point are directed.

## References

* [Stacks Project, Tag 086V](https://stacks.math.columbia.edu/tag/086V)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {I : Type u} [Category.{u} I] [IsCofiltered I]

/-- Let `q : A → X` be continuous, `p i : X → X' i`, and `f i : A' i → X' i` open such that every
pair of points `x` of `X` and `a` of `A' i` with the same image in `X' i` comes from a point of `A`.
If the inverse images of the open sets of the `A' i` are a basis of `A`, every point in the image of
`q` has a basis of neighbourhoods of inverse images of open sets of the `X' i`. -/
private theorem exists_nhd_stage_of_chart {ι A X : Type*} {A' X' : ι → Type*}
    [TopologicalSpace A] [TopologicalSpace X] [∀ i, TopologicalSpace (A' i)]
    [∀ i, TopologicalSpace (X' i)] {q : A → X} (r : ∀ i, A → A' i) (p : ∀ i, X → X' i)
    (f : ∀ i, A' i → X' i) (hq : Continuous q) (hf : ∀ i, IsOpenMap (f i))
    (hcomm : ∀ i a, p i (q a) = f i (r i a))
    (hlift : ∀ i x a, p i x = f i a → ∃ a' : A, q a' = x ∧ r i a' = a)
    (hbasis : ∀ a U, IsOpen U → a ∈ U → ∃ i V, IsOpen V ∧ r i a ∈ V ∧ r i ⁻¹' V ⊆ U)
    {W : Set X} (hW : IsOpen W) {a : A} (ha : q a ∈ W) :
    ∃ i O, IsOpen O ∧ p i (q a) ∈ O ∧ p i ⁻¹' O ⊆ W := by
  obtain ⟨i, V, hV, haV, hVW⟩ := hbasis a (q ⁻¹' W) (hW.preimage hq) ha
  refine ⟨i, f i '' V, hf i V hV, ⟨r i a, haV, (hcomm i a).symm⟩, fun x ⟨b, hb, hxb⟩ ↦ ?_⟩
  obtain ⟨a', rfl, rfl⟩ := hlift i x b hxb.symm
  exact hVW hb

/-- In a cofiltered limit of schemes of the site with affine transition morphisms, the inverse
images of the open sets of the stages are a basis of the topology on points. -/
private theorem exists_nhd_stage_of_isLimit {R : I ⥤ BigFppfOver B S hS}
    (hR : ∀ {j k : I} (g : j ⟶ k),
      _root_.AlgebraicGeometry.IsAffineHom ((R ⋙ BigFppfOver.toScheme B S hS).map g))
    {c : Cone R} (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c))
    (a : points B S hS (yoneda.obj c.pt)) (U : Set (points B S hS (yoneda.obj c.pt)))
    (hU : IsOpen U) (ha : a ∈ U) :
    ∃ (j : I) (V : Set (points B S hS (yoneda.obj (R.obj j)))), IsOpen V ∧
      pointsMap B S hS (yoneda.obj c.pt) (yoneda.map (c.π.app j)) a ∈ V ∧
      pointsMap B S hS (yoneda.obj c.pt) (yoneda.map (c.π.app j)) ⁻¹' V ⊆ U := by
  let e := schemePointsHomeomorph B S hS
  have := @hR
  obtain ⟨_, ⟨j, V, -, rfl⟩, haV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    (isBasis_preimage_isAffineOpen (R ⋙ BigFppfOver.toScheme B S hS) _ hc)
    (U := ⟨(e c.pt).symm ⁻¹' U, hU.preimage (e c.pt).symm.continuous⟩) (x := e c.pt a) (by simpa)
  have h (b : points B S hS (yoneda.obj c.pt)) :
      e (R.obj j) (pointsMap B S hS (yoneda.obj c.pt) (yoneda.map (c.π.app j)) b) =
        (BigFppfOver.toScheme B S hS).map (c.π.app j) (e c.pt b) := by
    simp only [e, schemePointsHomeomorph_apply, pointsToScheme_pointsMap_yoneda]
  refine ⟨j, e (R.obj j) ⁻¹' V.1, V.2.preimage (e (R.obj j)).continuous, ?_, fun b hb ↦ ?_⟩
  · rw [Set.mem_preimage, h]
    exact haV
  · rw [Set.mem_preimage, Set.mem_preimage, h] at hb
    simpa using hVU hb

variable (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The inverse images of the open sets of the `|D i|` are a basis of the topology of `|lim D|`. -/
private theorem exists_nhd_stage_limit (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    {W : Set (points B S hS (limit D))} (hW : IsOpen W) {x : points B S hS (limit D)}
    (hx : x ∈ W) :
    ∃ (i : I) (V : Set (points B S hS (D.obj i))), IsOpen V ∧
      pointsMap B S hS (limit D) (limit.π D i) x ∈ V ∧
      pointsMap B S hS (limit D) (limit.π D i) ⁻¹' V ⊆ W := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨U, f, a₀, hU, hf, ha₀⟩ := exists_affine_etale_chart_of_point B S hS (D.obj i) (hD i)
    (pointsMap B S hS (limit D) (limit.π D i) x)
  let C := affineChartSystem B S hS i D ⟨U, hU⟩ f hAffine
  let L := C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hconv)
  obtain ⟨a, rfl, -⟩ := exists_points_of_isPullback B S hS L.isPullback x a₀ ha₀.symm
  obtain ⟨j, V, hV⟩ := exists_nhd_stage_of_chart
    (fun j : Over i ↦ pointsMap B S hS (yoneda.obj L.cone.pt) (yoneda.map (L.cone.π.app j)))
    (fun j ↦ pointsMap B S hS (limit D) (limit.π D j.left))
    (fun j ↦ pointsMap B S hS (yoneda.obj (C.siteDiagram.obj j)) (C.stageMap j))
    (continuous_pointsMap B S hS L.toLimit)
    (fun j ↦ isOpenMap_pointsMap_of_presheafEtale B S hS (C.stageMap j)
      (presheaf_of_isPullback B S hS (C.isPullback j).flip hf))
    (fun j y ↦ by
      rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, L.toLimit_comp_limitπ j])
    (fun j ↦ exists_points_of_isPullback B S hS (L.isPullback_stage j))
    (exists_nhd_stage_of_isLimit B S hS C.isAffineHom_map L.schemeIsLimit) hW hx
  exact ⟨j.left, V, hV⟩

/-- Let `D` be a cofiltered inverse system of algebraic spaces over `S` with affine transition
morphisms, such that the limits of its affine charts lie in the site.  The topology of `|lim D|` is
the coarsest one for which the projections to the `|D i|` are continuous. -/
theorem pointTopology_limit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) :
    pointTopology B S hS (limit D) =
      ⨅ i : I, TopologicalSpace.induced (pointsMap B S hS (limit D) (limit.π D i))
        (pointTopology B S hS (D.obj i)) := by
  refine le_antisymm (le_iInf fun i ↦
    continuous_iff_le_induced.1 (continuous_pointsMap B S hS (limit.π D i))) fun W hW ↦ ?_
  let _ := ⨅ i, TopologicalSpace.induced (pointsMap B S hS (limit D) (limit.π D i))
    (pointTopology B S hS (D.obj i))
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨i, V, hV, hxV, hVW⟩ := exists_nhd_stage_limit B S hS D hconv hD hAffine hW hx
  exact ⟨_, hVW, hV.preimage (continuous_iff_le_induced.2 (iInf_le _ i)), hxV⟩

/-- Let `D` be an inverse system of algebraic spaces over `S` with affine transition morphisms,
indexed by a cofiltered category that is small for the site.  The topology of `|lim D|` is the
coarsest one for which the projections to the `|D i|` are continuous. -/
@[stacks 086V]
theorem pointTopology_limit_of_isSiteSmall (hb : IsSiteSmall B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) :
    pointTopology B S hS (limit D) =
      ⨅ i : I, TopologicalSpace.induced (pointsMap B S hS (limit D) (limit.π D i))
        (pointTopology B S hS (D.obj i)) :=
  pointTopology_limit_of_siteContainsBaseChangeLimits B S hS D
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D hb) hD hAffine

/-- For a point `x` of `|lim D|`, the inverse images of the neighbourhood filters of its images in
the `|D i|` are directed. -/
theorem directedGE_comap_nhds_limitπ (x : points B S hS (limit D)) :
    Directed (· ≥ ·) fun i : I ↦ Filter.comap (pointsMap B S hS (limit D) (limit.π D i))
      (nhds (pointsMap B S hS (limit D) (limit.π D i) x)) := by
  have key {k i : I} (f : k ⟶ i) :
      Filter.comap (pointsMap B S hS (limit D) (limit.π D k))
          (nhds (pointsMap B S hS (limit D) (limit.π D k) x)) ≤
        Filter.comap (pointsMap B S hS (limit D) (limit.π D i))
          (nhds (pointsMap B S hS (limit D) (limit.π D i) x)) := by
    rw [← limit.w D f, pointsMap_comp, ← Filter.comap_comap]
    exact Filter.comap_mono (continuous_pointsMap B S hS (D.map f)).continuousAt.le_comap
  exact fun i j ↦ ⟨IsCofiltered.min i j, key (IsCofiltered.minToLeft i j),
    key (IsCofiltered.minToRight i j)⟩

end AlgebraicGeometry.Space
