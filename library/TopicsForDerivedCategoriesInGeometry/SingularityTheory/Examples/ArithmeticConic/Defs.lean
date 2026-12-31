/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.AlgebraicCurves.Models.SplitConicModel
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Ring.Defs

/-!
# The conic `xy = 25z²` over `ℤ[√-3]`: definitions

Let `R = ℤ[√-3]`, let `B` be a big fppf site that contains `Spec R`, and let `f : Y ⟶ Spec R` be the
conic `Y = Proj (R[x, y, z]/(xy - 25z²))` of [Lan26g, Example 8.5].  It is of finite type, so `Y` is
in the site.  This file defines `f` as a morphism of schemes and as a morphism of algebraic spaces
over `Spec R`; it holds definitions only.

## Main definitions

* `DCAG.Examples.ArithmeticConic.conicMap`: the conic, as a morphism of schemes.
* `DCAG.Examples.ArithmeticConic.base`: `Spec R` as an algebraic space over itself.
* `DCAG.Examples.ArithmeticConic.conic`: the conic, as a morphism of algebraic spaces.
* `DCAG.Examples.ArithmeticConic.basePointsEquiv`: the points of the base are the prime
  ideals of `R`.

## Implementation notes

In AxiomMath's notation `Y` is `DCAG.Models.GenusZero.conicScheme (25 : R)`, with coordinates
`T₁ = x`, `T₂ = y` and `T₀ = z`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory DCAG.Models.GenusZero
open DCAG.AlgebraicSpace

universe u

namespace DCAG.Examples.ArithmeticConic

/-- **The conic `Y = Proj (R[x, y, z]/(xy - 25z²))`** over `R = ℤ[√-3]`.  An abbreviation, so that
the properties of `conicScheme` and of its structure morphism apply. -/
abbrev conicOverBase : Scheme.{u} := conicScheme (25 : BaseRing.{u})

/-- The structure morphism `f : Y ⟶ Spec R` of the conic.  An abbreviation, so that the properties
of `conicToSpec`, among them properness, apply. -/
abbrev conicMap : conicOverBase.{u} ⟶ Spec (.of BaseRing.{u}) := conicToSpec (25 : BaseRing.{u})

variable {B : BigFppfSite.{u}} (hR : B.Contains (Spec (.of BaseRing.{u})))

/-- `Spec R`, as an object of the site over `Spec R`.  An abbreviation, so that its scheme is this
scheme. -/
abbrev baseObject : BigFppfOver B _ hR := Over.mk (𝟙 (B.obj hR))

/-- The conic, as an object of the site over `Spec R`.  It is in the site because it is of finite
type over `Spec R`.  An abbreviation, so that its scheme is this scheme. -/
abbrev conicObject : BigFppfOver B _ hR :=
  Over.mk (⟨conicMap⟩ : B.obj (X := conicOverBase)
    (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact conicMap hR) ⟶ B.obj hR)

/-- The structure morphism of the conic, as a morphism of the site over `Spec R`.  An abbreviation,
so that it is this morphism of schemes. -/
abbrev conicSiteHom : conicObject hR ⟶ baseObject hR := Over.homMk ⟨conicMap⟩ (Category.comp_id _)

/-- `Spec R` as an algebraic space over `Spec R`.  An abbreviation, so that the fibre products of
schemes, as algebraic spaces, exist for it. -/
abbrev base : AlgebraicSpaces B _ hR := schemeSpace (baseObject hR)

/-- The conic as an algebraic space over `Spec R`.  An abbreviation, so that the fibre products of
schemes, as algebraic spaces, exist for it. -/
abbrev total : AlgebraicSpaces B _ hR := schemeSpace (conicObject hR)

/-- **The conic bundle `f : Y ⟶ Spec R`**, as a morphism of algebraic spaces.  An abbreviation, so
that the fibre products along morphisms of schemes exist for it. -/
abbrev conic : total hR ⟶ base hR := schemeSpaceMap (conicSiteHom hR)

/-- The points of the base, as an algebraic space, are the prime ideals of `R`. -/
def basePointsEquiv : Pts (base hR) ≃ Spec (.of BaseRing.{u}) :=
  pointsEquivScheme B _ hR (baseObject hR)

end DCAG.Examples.ArithmeticConic
