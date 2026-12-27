/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Regular

/-!
# Log resolutions

## Main definitions

* `AlgebraicGeometry.IsLogResolution`: a morphism is a log resolution of $(W, B)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (3).
-/

@[expose] public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry

/-- **Definition 9.9 (3)** (`def:pairs`), log resolutions.

Source statement: "Let $B$ be a $\mathbb{Q}$-divisor on $W$.  A log resolution of $(W,B)$ is a
projective birational morphism $h\colon Y \to W$ such that $Y$ is regular, $\operatorname{Exc}(h)$
has pure codimension one, and $\operatorname{Exc}(h) \cup h^{-1}_\ast(\operatorname{Supp}(B))$ is
the support of a strict normal crossings divisor.  Here $h^{-1}_\ast(\operatorname{Supp}(B))$ is the
union of the strict transforms of the components of $B$."

Projective morphisms are those of [Stacks, Tag 01W8], AxiomMath's `AlgebraicGeometry.IsProjective`.
The exceptional locus may be empty, and then it has pure codimension one. -/
@[paper Lan26m "def:pairs" "(3)"]
structure IsLogResolution {W Y : Scheme.{u}} [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (B : AlgebraicCycle W ℚ) : Prop where
  /-- The morphism is projective. -/
  isProjective : IsProjective h
  /-- The morphism is birational. -/
  isBirational : IsBirational h
  /-- The source is regular. -/
  isRegular : IsRegular Y
  /-- Every generic point of the exceptional locus has codimension one. -/
  coheight_eq_one : ∀ y ∈ h.exceptionalLocus, (∀ z ∈ h.exceptionalLocus, z ⤳ y → z = y) →
    coheight y = 1
  /-- The exceptional locus together with the strict transform of the support of `B` is the support
  of a strict normal crossings divisor. -/
  hasStrictNormalCrossingsSupport : HasStrictNormalCrossingsSupport
    (h.exceptionalLocus ⊔ (strictTransformCycle h B).closedSupport)

end AlgebraicGeometry
