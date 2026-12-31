/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealSupportUnitLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# The support of a sheaf of ideals on a chart

Let `ℐ` be a sheaf of ideals on the small étale site of an algebraic space `X` that is cartesian on
affine charts. On an étale chart, a point that maps to the complement of the zero locus of `ℐ` does
not lie in the support of the ideal sheaf that `ℐ` induces.

## Main definitions

* `AlgebraicGeometry.Space.chartUnitLocusPreimage`: the preimage in a chart of the locus where `ℐ`
  is the unit ideal.

## Main results

* `AlgebraicGeometry.Space.isOpen_chartUnitLocusPreimage`: this preimage is open.
* `AlgebraicGeometry.Space.obj_eq_top_of_forall_mem_chartUnitLocusPreimage`: a chart that maps to
  the unit locus has unit ideal.
* `AlgebraicGeometry.Space.mem_support_compl_of_mem_chartUnitLocusPreimage`: a point over the unit
  locus does not lie in the support.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-- The points of the scheme of an étale chart that map to the unit locus of `ℐ`. -/
def chartUnitLocusPreimage (A : SmallEtale B S hS X.1) : Set (chartScheme A) :=
  chartSchemeToPoints B S hS X.1 A ⁻¹' idealUnitLocus B S hS X I

/-- A point of a chart lies in the preimage of the unit locus if and only if its image in `X` lies
in the unit locus. -/
theorem mem_chartUnitLocusPreimage_iff (A : SmallEtale B S hS X.1) (x : chartScheme A) :
    x ∈ chartUnitLocusPreimage B S hS X I A ↔
      chartSchemeToPoints B S hS X.1 A x ∈ idealUnitLocus B S hS X I := Iff.rfl

/-- A point of a chart lies in the preimage of the unit locus if and only if the corresponding point
of the represented presheaf maps to the unit locus. -/
theorem mem_chartUnitLocusPreimage_iff_pointsMap (A : SmallEtale B S hS X.1)
    (x : chartScheme A) :
    x ∈ chartUnitLocusPreimage B S hS X I A ↔
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj A)) A.obj.hom
          ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A)).symm x) ∈
        idealUnitLocus B S hS X I := by
  rw [chartUnitLocusPreimage, Set.mem_preimage,
    chartSchemeToPoints_eq_pointsMap_pointsEquivScheme_symm]

/-- The preimage of the unit locus in the scheme of a chart is the image of the preimage in the
points of the represented presheaf. -/
theorem chartUnitLocusPreimage_eq_image (A : SmallEtale B S hS X.1) :
    chartUnitLocusPreimage B S hS X I A =
      pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A) ''
        (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj A)) A.obj.hom ⁻¹'
          idealUnitLocus B S hS X I) := by
  ext x
  refine ⟨fun hx ↦ ⟨_, (mem_chartUnitLocusPreimage_iff_pointsMap B S hS X I A x).1 hx, ?_⟩, ?_⟩
  · exact (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A)).apply_symm_apply x
  · rintro ⟨y, hy, rfl⟩
    refine (mem_chartUnitLocusPreimage_iff_pointsMap B S hS X I A _).2 ?_
    have hyx : (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A)).symm
        (pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A) y) = y :=
      (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A)).symm_apply_apply y
    rw [hyx]
    exact hy

/-- The preimage of the unit locus in a chart is open. -/
theorem isOpen_chartUnitLocusPreimage (A : SmallEtale B S hS X.1) :
    IsOpen (chartUnitLocusPreimage B S hS X I A) := by
  have hopen : IsOpen (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj A)) A.obj.hom ⁻¹'
        idealUnitLocus B S hS X I) :=
    (continuous_pointsMap B S hS A.obj.hom).isOpen_preimage _ (isOpen_idealUnitLocus B S hS X I)
  rw [isOpen_pointTopology_yoneda_iff_isOpen_image] at hopen
  rw [chartUnitLocusPreimage_eq_image]
  exact hopen

/-- If all points of a chart lie over the unit locus, then the charts over it with unit ideal cover
it. -/
private theorem unitSieve_mem_topology_of_forall (P : SmallEtale B S hS X.1)
    (h : ∀ x : chartScheme P, x ∈ chartUnitLocusPreimage B S hS X I P) :
    unitSieve B S hS X I P ∈ SmallEtale.topology B S hS X.1 P := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  obtain ⟨W, g, hW, w, hw⟩ := (mem_idealUnitLocus_iff_exists_over B S hS X I P
    ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj P)).symm x)).1
      ((mem_chartUnitLocusPreimage_iff_pointsMap B S hS X I P x).1 (h x))
  refine ⟨W, g, hW, pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj W) w, ?_⟩
  rw [← pointsToScheme_pointsMap_yoneda, hw]
  exact (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj P)).apply_symm_apply x

/-- If all points of a chart lie over the unit locus of `ℐ`, then the sections of `ℐ` over the chart
are the unit ideal. -/
theorem obj_eq_top_of_forall_mem_chartUnitLocusPreimage (P : SmallEtale B S hS X.1)
    (h : ∀ x : chartScheme P, x ∈ chartUnitLocusPreimage B S hS X I P) :
    I.obj (op P) = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ I.isSheaf z ?_
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (unitSieve_mem_topology_of_forall B S hS X I P h)
  intro Y g hg
  exact hg.ge Submodule.mem_top

/-- A point of the chart given by an open subscheme and its image in the larger chart map to the
same point of `X`. -/
private theorem chartSchemeToPoints_ι_openChart (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) (x : chartScheme (openChart B S hS X.1 A V)) :
    chartSchemeToPoints B S hS X.1 A (V.ι x) =
      chartSchemeToPoints B S hS X.1 (openChart B S hS X.1 A V) x := by
  have h := chartSchemeToPoints_map B S hS X.1 (openChartInclusion B S hS X.1 A V) x
  rw [toScheme_map_toOver_map_openChartInclusion] at h
  exact h

/-- Every point of the chart given by an open subscheme inside the preimage of the unit locus lies
over the unit locus. -/
theorem forall_mem_chartUnitLocusPreimage_openChart (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).Opens}
    (hV : (V : Set (chartScheme A)) ⊆ chartUnitLocusPreimage B S hS X I A)
    (x : chartScheme (openChart B S hS X.1 A V)) :
    x ∈ chartUnitLocusPreimage B S hS X I (openChart B S hS X.1 A V) := by
  have hmem := (mem_chartUnitLocusPreimage_iff B S hS X I A _).1
    (hV ((Scheme.Opens.range_ι V).le ⟨x, rfl⟩))
  rwa [mem_chartUnitLocusPreimage_iff, ← chartSchemeToPoints_ι_openChart]

/-- The sections of `ℐ` over the chart given by an open subscheme inside the preimage of the unit
locus are the unit ideal. -/
theorem obj_openChart_eq_top_of_subset (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).Opens}
    (hV : (V : Set (chartScheme A)) ⊆ chartUnitLocusPreimage B S hS X I A) :
    I.obj (op (openChart B S hS X.1 A V)) = ⊤ :=
  obj_eq_top_of_forall_mem_chartUnitLocusPreimage B S hS X I _
    (forall_mem_chartUnitLocusPreimage_openChart B S hS X I A hV)

/-- A point of a chart over the unit locus has an affine open neighbourhood over which the sections
of `ℐ` are the unit ideal. -/
theorem exists_affineOpen_obj_openChart_eq_top (A : SmallEtale B S hS X.1) (x : chartScheme A)
    (hx : x ∈ chartUnitLocusPreimage B S hS X I A) :
    ∃ V : (chartScheme A).affineOpens,
      x ∈ V.1 ∧ I.obj (op (openChart B S hS X.1 A V.1)) = ⊤ := by
  obtain ⟨V, hVmem, hxV, hVle⟩ :=
    Opens.isBasis_iff_nbhd.mp (chartScheme A).isBasis_affineOpens
      (show x ∈ (⟨chartUnitLocusPreimage B S hS X I A,
        isOpen_chartUnitLocusPreimage B S hS X I A⟩ : (chartScheme A).Opens) from hx)
  exact ⟨⟨V, hVmem⟩, hxV,
    obj_openChart_eq_top_of_subset B S hS X I A (fun _ hy ↦ hVle hy)⟩

variable (hI : IsCartesianOnAffineCharts I.toSheafOfModules)

/-- A point of a chart over the unit locus of `ℐ` does not lie in the support of the ideal sheaf
that `ℐ` induces on the chart. -/
theorem mem_support_compl_of_mem_chartUnitLocusPreimage (A : SmallEtale B S hS X.1)
    (x : chartScheme A) (hx : x ∈ chartUnitLocusPreimage B S hS X I A) :
    x ∈ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens) :=
  (mem_support_compl_iff_exists_affineOpen B S hS X I hI A x).2
    (exists_affineOpen_obj_openChart_eq_top B S hS X I A x hx)

end AlgebraicGeometry.Space
