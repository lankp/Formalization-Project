/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import Mathlib.FieldTheory.RatFunc.Basic
public import SchemeTheory.AlgebraicCurves.InseparablePlaneCubic.Defs
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison

/-!
# The definitions of the examples over a field

A proper scheme over a field as an algebraic space, the structure morphism of the plane cubic
`y²z + x³ - tz³ = 0`, and the field `𝔽₃(t)`.  This file holds definitions only; their API is in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/NonSmoothCubic.lean`,
which imports it.

## Main definitions

* `DCAG.Examples.overFieldHom`: the structure morphism of a proper scheme over a field,
  as a morphism of algebraic spaces.
* `DCAG.Examples.negPlaneCubicHom`: the structure morphism of the plane cubic.
* `DCAG.Examples.RatFuncThree`: the field `𝔽₃(t)`.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*, Example 1.2.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.Curves.InseparableGenus DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.Examples

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section OverField

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
  {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]

variable (hS) in
/-- A proper scheme `Y` over `k`, as an object of the site over `S`; the site contains `Y` because
it contains `Spec k`.  An abbreviation, so that its scheme is this scheme. -/
abbrev overFieldObject : BigFppfOver B S hS :=
  Over.mk (⟨f ≫ σ⟩ : B.obj (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hk) ⟶ B.obj hS)

variable (hS) in
/-- The structure morphism `Y ⟶ Spec k`, as a morphism of the site over `S`.  An abbreviation, so
that it is this morphism of schemes. -/
abbrev overFieldSiteHom : overFieldObject hS hk σ f ⟶ AlgebraicSpace.fieldObject hS hk σ :=
  Over.homMk ⟨f⟩ rfl

variable (hS) in
/-- The structure morphism `Y ⟶ Spec k`, as a morphism of algebraic spaces.  An abbreviation, so
that it is given by a morphism of the site. -/
abbrev overFieldHom :
    yonedaSpace B S hS (overFieldObject hS hk σ f) ⟶ AlgebraicSpace.fieldSpace hS hk σ :=
  ObjectProperty.homMk (yoneda.map (overFieldSiteHom hS hk σ f))

end OverField

section PlaneCubic

variable {k : Type u} [Field k]

/-- The structure morphism of the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` over `k`. -/
abbrev negPlaneCubicHom (t : k) : negPlaneCubicCurve k t ⟶ Spec (.of k) :=
  negPlaneCubicEmbedding k t ≫ projToSpecCoeff k 2

end PlaneCubic

/-- The field `𝔽₃(t)`, in the universe `u`.  An abbreviation, so that the field structure of the
rational functions applies. -/
abbrev RatFuncThree : Type u := ULift.{u} (RatFunc (ZMod 3))

/-- The variable `t` of `𝔽₃(t)`. -/
abbrev RatFuncThree.t : RatFuncThree.{u} := ULift.up RatFunc.X

end DCAG.Examples
