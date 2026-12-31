/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RegularSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence

/-!
# Points of étale charts over a geometric point

## Main definitions

* `AlgebraicGeometry.Space.chartPoint` is the point of the scheme underlying an étale neighbourhood
  of a geometric point that the geometric point gives.

## Main results

* `AlgebraicGeometry.Space.exists_chartLift_of_isSurjective`: a geometric point lifts to every
  surjective étale scheme chart.

## References

* [Stacks Project, Tag 0844](https://stacks.math.columbia.edu/tag/0844)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The point of the scheme underlying a small étale neighbourhood of a geometric point that the
geometric point gives. -/
abbrev chartPoint {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x) :
    chartScheme V.chart :=
  (chartGeometricPoint V).hom (closedPoint (chartGeometricPoint V).residueField)

include hX in
/-- A geometric point of `X` lifts to every surjective étale scheme chart of `X`. -/
theorem exists_chartLift_of_isSurjective (C : SmallEtale B S hS X)
    (hC : IsSurjective B S hS C.obj.hom) (x : GeometricPoint B S hS X) :
    ∃ p : x.val.siteObject ⟶ C.obj.left,
      C.obj.hom.app (op x.val.siteObject) p = x.val.value := by
  obtain ⟨t, ht⟩ := hC x.image
  obtain ⟨y, -, hmap⟩ := exists_geometricPoint_lift_of_isEtale B S hS
    (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS C.obj.left) hX C.obj.hom
    (isEtale_of_presheaf_etale B S hS C.property) x t ht
  obtain ⟨xv, hxv⟩ := x
  cases hmap
  exact ⟨y.val.value, rfl⟩

end AlgebraicGeometry.Space

end
