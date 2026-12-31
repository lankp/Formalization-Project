/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre

/-!
# The points of a fibre

The fibre of a morphism of algebraic spaces over a point is nonempty if and only if the point lies
in the image.

## Main results

* `DCAG.DirectImageLocalization.nonempty_pts_pullback_iff_mem_range`: the points over which
  the fibre is nonempty.

## References

* [Stacks] The Stacks Project, Tag 03H4.

## Tags

fibre, points of an algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

namespace DCAG.DirectImageLocalization

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The fibre of a morphism `f : Y ⟶ X` over a point `x` of `X`, represented by `Spec κ ⟶ X`, is
nonempty if and only if `x` lies in the image of `|Y|` ([Stacks, Tag 03H4]). -/
theorem nonempty_pts_pullback_iff_mem_range (f : Y ⟶ X) {x : Pts X} {r : Representative X}
    (hr : r.Represents x) : Nonempty (Pts (pullback f r.hom)) ↔ x ∈ Set.range (ptsMap f) := by
  refine ⟨fun ⟨z⟩ ↦ ⟨ptsMap (pullback.fst f r.hom) z, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · rw [← BaseChange.ptsMap_comp_apply, pullback.condition, BaseChange.ptsMap_comp_apply,
      BaseChange.ptsMap_hom_eq, hr]
  · obtain ⟨z, -⟩ := exists_point_of_isPullback B S hS (IsPullback.of_hasPullback f r.hom) y
      (AlgebraicSpace.tautological hS r.contained r.toBase).point
      (hy.trans (hr.symm.trans (BaseChange.ptsMap_hom_eq r _).symm))
    exact ⟨z⟩

end DCAG.DirectImageLocalization
