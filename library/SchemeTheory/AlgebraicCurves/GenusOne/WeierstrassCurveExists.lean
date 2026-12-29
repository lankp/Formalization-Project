/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/WeierstrassCurveExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusOne.Basic
public import SchemeTheory.AlgebraicCurves.Stacks.WeierstrassFamilyFibres
public import SchemeTheory.AlgebraicCurves.Stacks.WeierstrassFamilySmooth
public import SchemeTheory.AlgebraicCurves.Stacks.WeierstrassFamilyProper
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.Varieties.Defs.Projective
public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# Smooth projective curves of genus one exist over every field

The plane cubic `projOf C` of an elliptic Weierstrass curve `C` over a field `k` is a smooth
projective curve of genus one over `k`. Smoothness is
`AlgebraicGeometry.ModuliEllipticCurves.Weierstrass.smoothOfRelativeDimension_projectionOf`. The
genus is `AlgebraicGeometry.ModuliEllipticCurves.Weierstrass.genus_projectionOf`. Being a curve is
`AlgebraicGeometry.GenusOne.isCurve`, and projectivity is [Stacks, Tag 0A26]. Every field carries
an elliptic Weierstrass curve, `WeierstrassCurve.ofJ 0`.

## Main results

* `AlgebraicGeometry.ModuliEllipticCurves.Weierstrass.isCurve_projectionOf`,
  `AlgebraicGeometry.ModuliEllipticCurves.Weierstrass.isProjectiveVariety_projectionOf`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

variable {k : Type u} [Field k] (C : WeierstrassCurve k) [C.IsElliptic]

/-- The plane cubic of an elliptic curve over a field is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_projectionOf_of_isElliptic :
    SmoothOfRelativeDimension 1 (projectionOf C) :=
  smoothOfRelativeDimension_projectionOf C C.isUnit_Δ

/-- The plane cubic of an elliptic curve over a field is a curve. -/
theorem isCurve_projectionOf : IsCurve k (projectionOf C) :=
  have := smoothOfRelativeDimension_projectionOf_of_isElliptic C
  GenusOne.isCurve (projectionOf C) (finrank_structureSheafCohomology_projectionOf_zero C)

end AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

end
