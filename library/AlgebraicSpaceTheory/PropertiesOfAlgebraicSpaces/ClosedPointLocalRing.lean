/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper

/-!
# The closed point of the spectrum of a local ring as an algebraic space

The spectrum of a local ring `R`, as an algebraic space, has one closed point, and this is the
closed point of `Spec R`.

## Main results

* `DCAG.AlgebraicSpace.pointsToScheme_eq_closedPoint_of_isClosedPt`: the statement above.

## Tags

local ring, closed point, algebraic space
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `T` be the spectrum of a local ring `R`.  A closed point of the algebraic space `T` is the
closed point of `Spec R`. -/
theorem pointsToScheme_eq_closedPoint_of_isClosedPt {R : Type u} [CommRing R] [IsLocalRing R]
    {T : BigFppfOver B S hS} (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    {t : Pts (yonedaSpace B S hS T)} (ht : IsClosedPt t) :
    e.hom (pointsToScheme B S hS T t) = closedPoint R := by
  have h := e.schemeIsoToHomeo.isClosedMap _ (isClosed_image_pointsToScheme B S hS T ht)
  rw [Set.image_singleton, Set.image_singleton] at h
  exact ((specializes_closedPoint (e.hom (pointsToScheme B S hS T t))).mem_closed h rfl).symm

end DCAG.AlgebraicSpace
