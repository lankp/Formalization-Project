/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Existence
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Divisor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
public import Preliminaries.Tags.Attribute

/-!
# Canonical divisors defined by the same rational section

Let $h \colon Y \to W$ be a proper birational morphism of normal Noetherian schemes, $\omega$ a
dualizing complex of `W` and `s` a rational section of $\omega$.  The canonical divisor $K_Y$ is the
one associated with $h^!\omega$ and the rational section $s_Y$ which corresponds to `s` under the
trace. Hence it is a function of `h`, $\omega$ and `s`; for the identity it is $K_W$.

## Main definitions

* `AlgebraicGeometry.RationalSection.properShriek`: the rational section $s_Y$.
* `AlgebraicGeometry.canonicalDivisor`: the divisor $K_Y$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y]
  {ω : quasiCoherentDerivedCategory W}

/-- **Definition 9.9 (1)** (`def:pairs`), the rational section $s_Y$ of $h^!\omega$, for a rational
section `s` of $\omega$.

Source statement: "Set $s_Y := \tau_\eta^{-1}(s)$ at the generic point of $Y$ over $\eta$."

It is characterized by `AlgebraicGeometry.existsUnique_rationalSection_properShriek`. -/
@[paper Lan26m "def:pairs" "(1, the rational section on Y)"]
def RationalSection.properShriek [IsReduced Y] (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    RationalSection ((DCAG.Duality.properShriek h).obj ω).obj :=
  (existsUnique_rationalSection_properShriek h hh hω s).choose

/-- **Definition 9.9 (1)** (`def:pairs`), the canonical divisor $K_Y$ defined by the same rational
section as $K_W$.

Source statement: "Throughout, $K_Y$ denotes the canonical divisor associated with
$h^!\omega^\bullet_W$ and $s_Y$.  We say that $K_Y$ is defined by the same rational section as
$K_W$." -/
@[paper Lan26m "def:pairs" "(1, the same rational section)"]
def canonicalDivisor (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    [IsNormal Y]
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) : AlgebraicCycle Y ℤ :=
  (s.properShriek h hh hω).divisor (isDualizingComplex_properShriek h ω hω)

end AlgebraicGeometry
