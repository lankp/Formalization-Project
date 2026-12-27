/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LocalRing
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Domination

/-!
# The discrepancy depends only on the local ring

## Main results

* `AlgebraicGeometry.discrepancy_comp_strictTransform`: a prime divisor and its strict transform on
  a further model have the same discrepancy.
* `AlgebraicGeometry.discrepancy_eq_of_localRing_eq`: prime divisors on two models with the same
  image and the same local ring in the function field have the same discrepancy.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (1).

## Tags

discrepancy, strict transform, birational morphism
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y Y' Y₁ Y₂ : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  [IsNoetherian Y'] [IsNormal Y'] [IsNoetherian Y₁] [IsNormal Y₁] [IsNoetherian Y₂] [IsNormal Y₂]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- At a point of `Y'` above the open subset over which `g` is an isomorphism, the discrepancy for
the composite of `g` and `h` is the discrepancy for `h` at the image. -/
theorem discrepancy_comp_of_mem_isoOpen (g : Y' ⟶ Y) (h : Y ⟶ W) [IsProper g] [IsProper h]
    (hg : IsBirational g) (hh : IsBirational h) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y'}
    (hy : g y ∈ g.isoOpen) :
    discrepancy (g ≫ h) (hg.comp hh) hω s hΔ y = discrepancy h hh hω s hΔ (g y) := by
  have := isIso_stalkMap_of_isIso_restrict g g.isoOpen hy
  rw [discrepancy, discrepancy, canonicalDivisor_comp g h hg hh hω s,
    ratCartierPullback_comp g h hg.isMaximallyDominating hh.isMaximallyDominating,
    ratCartierPullback_apply_of_isIso_stalkMap, canonicalDivisor_apply g hg _ _ hy]
  rfl

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies`), strict transforms.

Source statement: "Let $g\colon Y^\prime \to Y$ be a proper birational morphism with $Y^\prime$
normal and $F$ be a prime divisor of $Y$. […] Then $a(g^{-1}_\ast F, W,\Delta) = a(F, W,\Delta)$."

The prime divisor `F` is given by its generic point `y`. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(1, strict transforms)"]
theorem discrepancy_comp_strictTransform (g : Y' ⟶ Y) (h : Y ⟶ W) [IsProper g] [IsProper h]
    (hg : IsBirational g) (hh : IsBirational h) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y}
    (hy : coheight y = 1) :
    discrepancy (g ≫ h) (hg.comp hh) hω s hΔ (strictTransform g hg hy) =
      discrepancy h hh hω s hΔ y := by
  rw [discrepancy_comp_of_mem_isoOpen g h hg hh hω s hΔ
    (apply_strictTransform_mem_isoOpen g hg hy), apply_strictTransform]

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies`), the local ring.

Source statement: "For $k = 1, 2$, let $h_k\colon Y_k \to W$ be a proper birational morphism with
$Y_k$ normal and $F_k \subseteq Y_k$ be a prime divisor. […] More generally, if the generic points
of $F_1$ and $F_2$ have the same image $w$ in $W$ and the same local ring inside the function field
of the component of $W$ containing $w$, then $a(F_1, W,\Delta) = a(F_2, W,\Delta)$."

The point `η` is the generic point of the component of `W`, and its local ring is the function
field.  If `W` is separated, the condition on the image is automatic by
`AlgebraicGeometry.apply_eq_of_localRing_eq`. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(1, local rings)"]
theorem discrepancy_eq_of_localRing_eq (hW : IsExcellentScheme W) (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    [IsProper h₁] [IsProper h₂] (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y₁ : Y₁} {y₂ : Y₂} (hy₁ : coheight y₁ = 1)
    (hy₂ : coheight y₂ = 1) (hy : h₁ y₁ = h₂ y₂) {η : W}
    (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η) (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : localRingInFunctionField h₁ y₁ hη₁ = localRingInFunctionField h₂ y₂ hη₂) :
    discrepancy h₁ hh₁ hω s hΔ y₁ = discrepancy h₂ hh₂ hω s hΔ y₂ := by
  obtain ⟨Y₃, _, _, g₁, g₂, _, _, hg₁, hg₂, e⟩ :=
    exists_isNormal_isBirational_comp_eq hW h₁ h₂ hh₁ hh₂
  rw [← discrepancy_comp_strictTransform g₁ h₁ hg₁ hh₁ hω s hΔ hy₁,
    ← discrepancy_comp_strictTransform g₂ h₂ hg₂ hh₂ hω s hΔ hy₂,
    strictTransform_eq_of_localRing_eq hg₁ hg₂ hh₁ e hy₁ hy₂ hy hη₁ hη₂ hR]
  congr 1

end AlgebraicGeometry
