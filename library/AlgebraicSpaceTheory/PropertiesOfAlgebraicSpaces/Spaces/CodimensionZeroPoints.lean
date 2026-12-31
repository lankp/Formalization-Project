/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CodimensionZeroPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# Points of codimension zero of an algebraic space

## Main results

* `AlgebraicGeometry.Space.localRingDimension_eq_zero_iff_exists_etale_genericPoint`: a point has
  codimension zero if and only if an étale chart has a generic point over it.
* `AlgebraicGeometry.Space.localRingDimension_eq_zero_iff_all_etale_genericPoints`: a point has
  codimension zero if and only if all points over it of all étale charts are generic points.
* `AlgebraicGeometry.Space.codimensionZeroPoints_dense`: the points of codimension zero are dense.

## References

* [Stacks Project, Tag 0BAQ](https://stacks.math.columbia.edu/tag/0BAQ)
* [Stacks Project, Tag 0BAR](https://stacks.math.columbia.edu/tag/0BAR)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A point has codimension zero if and only if an étale chart has a generic point over it. -/
@[stacks 0BAQ "condition (2)"]
theorem localRingDimension_eq_zero_iff_exists_etale_genericPoint
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    localRingDimension B S hS x = 0 ↔
      ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
        (u : (BigFppfOver.toScheme B S hS).obj U),
        IsEtale B S hS a ∧ ChartPoint B S hS U a u x ∧
          u ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U) := by
  rw [localRingDimension_eq_iff_hasChartLocalRingDimension B S hS hF x 0]
  exact exists_congr fun U ↦ exists_congr fun a ↦ exists_congr fun u ↦
    and_congr (isEtale_iff_presheaf_of_yoneda B S hS a).symm
      (and_congr_right' (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints _ _))

/-- A point has codimension zero if and only if all points over it of all étale charts are generic
points. -/
@[stacks 0BAQ "condition (3)"]
theorem localRingDimension_eq_zero_iff_all_etale_genericPoints
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    localRingDimension B S hS x = 0 ↔
      ∀ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
        (u : (BigFppfOver.toScheme B S hS).obj U),
        IsEtale B S hS a → ChartPoint B S hS U a u x →
          u ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U) := by
  rw [localRingDimension_eq_iff_hasChartLocalRingDimension B S hS hF x 0]
  constructor
  · rintro ⟨U, a, u, ha, hxu, hdim⟩ V b v hb hv
    exact (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints _ _).mp
      ((hasChartLocalRingDimension_iff_allChartsLocalRingDimension B S hS hF x 0).mp
        ⟨U, a, u, ha, hxu, hdim⟩ V b v ((isEtale_iff_presheaf_of_yoneda B S hS b).mp hb) hv)
  · intro hall
    refine (hasChartLocalRingDimension_iff_allChartsLocalRingDimension B S hS hF x 0).mpr ?_
    intro U a u ha hxu
    exact (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints _ _).mpr
      (hall U a u ((isEtale_iff_presheaf_of_yoneda B S hS a).mpr ha) hxu)

/-- The points of codimension zero are dense. -/
@[stacks 0BAR]
theorem codimensionZeroPoints_dense (hF : IsAlgebraicSpace B S hS F) :
    Dense {x : points B S hS F | localRingDimension B S hS x = 0} := by
  obtain ⟨U, f, hsurj, hetale⟩ := hF.exists_atlas
  have hf : IsEtale B S hS f := (isEtale_iff_presheaf_of_yoneda B S hS f).mpr hetale
  have hdense : Dense ((schemePointsHomeomorph B S hS U).symm ''
      genericPoints ((BigFppfOver.toScheme B S hS).obj U)) :=
    (schemePointsHomeomorph B S hS U).symm.surjective.denseRange.dense_image
      (schemePointsHomeomorph B S hS U).symm.continuous
      (dense_iff_closure_eq.mpr genericPoints.closure)
  refine ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).mp
    hsurj).denseRange.dense_of_mapsTo
    (continuous_pointsMap B S hS f) hdense ?_
  rintro y ⟨z, hz, rfl⟩
  refine (localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hF _).mpr
    ⟨U, f, _, hf, chartPoint_pointsToScheme B S hS U f _, ?_⟩
  have hzeq : pointsToScheme B S hS U ((schemePointsHomeomorph B S hS U).symm z) = z :=
    (schemePointsHomeomorph B S hS U).apply_symm_apply z
  rwa [hzeq]

end AlgebraicGeometry.Space

end
