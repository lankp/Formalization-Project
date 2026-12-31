/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingIdealGeometricStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart

/-!
# Germs of regular functions on étale charts

## Main results

* `AlgebraicGeometry.Scheme.isUnit_of_basicOpen_eq_top`: a global function that vanishes nowhere is
  a unit.
* `AlgebraicGeometry.Space.etaleLocalRingGerm_chartRestrict`: restricting a function to a smaller
  étale neighbourhood of a geometric point does not change its germ.

## References

* [Stacks Project, Tag 0CZ7](https://stacks.math.columbia.edu/tag/0CZ7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

/-- A global section of the structure sheaf of a scheme that vanishes at no point is a unit. -/
theorem AlgebraicGeometry.Scheme.isUnit_of_basicOpen_eq_top {X : Scheme.{u}} (a : Γ(X, ⊤))
    (h : X.basicOpen a = ⊤) : IsUnit a :=
  RingedSpace.isUnit_of_isUnit_germ X.toLocallyRingedSpace.toRingedSpace ⊤ a fun z hz ↦
    (RingedSpace.mem_basicOpen X.toLocallyRingedSpace.toRingedSpace a z hz).1 (h.ge hz)

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The germ of a regular function does not change if the function is restricted to a smaller étale
neighbourhood. -/
theorem etaleLocalRingGerm_chartRestrict {x : GeometricPoint B S hS F}
    {U V : SmallEtaleNeighborhood x} (φ : V ⟶ U) (a : chartRing B S hS F hF U.chart) :
    etaleLocalRingGerm B S hS F x (op V) (chartRestrict (hF := hF) φ.hom a) =
      etaleLocalRingGerm B S hS F x (op U) a :=
  DFunLike.congr_fun (spaceGerm_naturality (x := x) (B := B) (S := S) (hS := hS) (F := F)
    (U := op U) (W := op V) φ.op) a

end AlgebraicGeometry.Space

end
