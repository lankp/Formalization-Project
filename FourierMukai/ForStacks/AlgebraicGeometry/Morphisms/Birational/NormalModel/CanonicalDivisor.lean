/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.LocalSubring
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.ConnectedFibers
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Domination
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.DivisorPushforward

/-!
# Canonical divisors of models

Let `X` be a normal integral Noetherian scheme with a dualizing complex $\omega$ and a rational
section `s`.  The canonical divisor $K_V$ of a model $\rho \colon V \to X$ is the one associated
with $\rho^!\omega$ and `s`; it is `AlgebraicGeometry.canonicalDivisor V.ρ V.isBirational hω s`.

## Main results

* `AlgebraicGeometry.NormalModel.canonicalDivisor_eq_canonicalDivisor_scheme`: for a morphism of
  models $\psi \colon V' \to V$, the divisor $K_{V'}$ is the canonical divisor associated with
  $\psi$ and the rational section which defines $K_V$.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.canonicalDivisor_apply_eq`: a prime divisor
  and its birational transform have the same coefficient in the canonical divisors.
* `AlgebraicGeometry.NormalModel.birationalTransform_canonicalDivisor`,
  `AlgebraicGeometry.NormalModel.birationalTransform_principalCycle_of_forall`,
  `AlgebraicGeometry.NormalModel.isRatLinearlyEquivalent_birationalTransform`: birational transforms
  to a model without new prime divisors.
* `AlgebraicGeometry.NormalModel.pushforward_canonicalDivisor`: $\psi_*K_{V'} = K_V$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.3, Remark
  10.4 (3), Lemmas 10.9 (2) and 10.11 (1).

## Tags

canonical divisor, model, birational transform, linear equivalence
-/

public section

open CategoryTheory Order Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

section Morphisms

variable [IsNormal X] {ω : quasiCoherentDerivedCategory X} (hω : IsDualizingComplex ω.obj)
  (s : RationalSection ω.obj) {V V' : NormalModel X} (ψ : V' ⟶ V)

omit [IsIntegral X] in
/-- The canonical divisor has coefficient zero at a point which is not of codimension one. -/
theorem canonicalDivisor_apply_eq_zero (V : NormalModel X) {y : V.scheme} (hy : coheight y ≠ 1) :
    canonicalDivisor V.ρ V.isBirational hω s y = 0 :=
  not_not.1 fun h0 ↦ hy ((s.properShriek V.ρ V.isBirational hω).isWeilDivisor_divisor
    (isDualizingComplex_properShriek V.ρ ω hω) h0)

/-- **Remark 10.4 (3)** (`subsec:klt-models-conventions-canonical`), the canonical divisor of `V'`.

Source statement: "Let $\psi\colon V^\prime \to V$ be a morphism of models. By [Lemma 9.10 (1)],
$K_{V^\prime}$ is the canonical divisor associated with $\psi$, the dualizing complex
$\rho^!\omega^\bullet_X$ of $V$, and the rational section which defines $K_V$." -/
@[paper Lan26m "subsec:klt-models-conventions-canonical" "(the canonical divisor)"]
theorem canonicalDivisor_eq_canonicalDivisor_scheme :
    canonicalDivisor V'.ρ V'.isBirational hω s =
      canonicalDivisor (Hom.scheme ψ) (isBirational_scheme ψ)
        (isDualizingComplex_properShriek V.ρ ω hω) (s.properShriek V.ρ V.isBirational hω) := by
  rw [← canonicalDivisor_comp]
  congr 1
  exact (Hom.scheme_ρ ψ).symm

/-- **Remark 10.4 (3)** (`subsec:klt-models-conventions-canonical`), strict transforms.

Source statement: "In particular, $\operatorname{coeff}_{\psi^{-1}_\ast P}(K_{V^\prime}) =
\operatorname{coeff}_P(K_V)$ for every prime divisor $P$ of $V$." -/
@[paper Lan26m "subsec:klt-models-conventions-canonical" "(strict transforms)"]
theorem canonicalDivisor_apply_strictTransform {y : V.scheme} (hy : coheight y = 1) :
    canonicalDivisor V'.ρ V'.isBirational hω s
        (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) =
      canonicalDivisor V.ρ V.isBirational hω s y := by
  rw [canonicalDivisor_eq_canonicalDivisor_scheme hω s ψ, canonicalDivisor_strictTransform]
  rfl

/-- **Remark 10.4 (3)** (`subsec:klt-models-conventions-canonical`), discrepancies: the coefficients
of $K_{V'} - \psi^*(K_V + B)$ are the discrepancies of $(V, B)$, computed with the dualizing complex
$\rho^!\omega$ of `V` and the rational section which defines $K_V$.

Source statement: "Moreover, let $B$ be a $\mathbb{Q}$-divisor on $V$ such that $K_V + B$ is
$\mathbb{Q}$-Cartier. Then $K_{V^\prime} - \psi^\ast(K_V + B) = \sum_F a(F,V,B)F$, where the sum
runs over all prime divisors $F$ of $V^\prime$." -/
@[paper Lan26m "subsec:klt-models-conventions-canonical" "(discrepancies)"]
theorem canonicalDivisor_sub_ratCartierPullback_apply {B : AlgebraicCycle V.scheme ℚ}
    (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B)) (y : V'.scheme) :
    canonicalDivisor V'.ρ V'.isBirational hω s y -
        ratCartierPullback (Hom.scheme ψ) (isBirational_scheme ψ).isMaximallyDominating hB y =
      discrepancy (Hom.scheme ψ) (isBirational_scheme ψ) (isDualizingComplex_properShriek V.ρ ω hω)
        (s.properShriek V.ρ V.isBirational hω) hB y := by
  rw [canonicalDivisor_eq_canonicalDivisor_scheme hω s ψ]
  rfl

/-- **Lemma 10.11** (`lem:klt-models-push`), (1), the first equality: the pushforward of the
canonical divisor is the canonical divisor.

Source statement: "We have $\psi_\ast K_{V^\prime} = K_V$."

The pushforward $\psi_*D$ is the birational transform of `D`. -/
@[paper Lan26m "lem:klt-models-push-push" "(canonical divisors)"]
theorem pushforward_canonicalDivisor [X.IsSeparated] (ψ : V' ⟶ V) :
    V'.birationalTransform V (canonicalDivisor V'.ρ V'.isBirational hω s) =
      canonicalDivisor V.ρ V.isBirational hω s := by
  ext y
  by_cases hy : coheight y = 1
  · rw [birationalTransform_apply_eq_strictTransform ψ _ hy,
      canonicalDivisor_apply_strictTransform]
  · rw [birationalTransform_apply_eq_zero _ fun _ h ↦ hy h.coheight_eq_one',
      canonicalDivisor_apply_eq_zero hω s V hy]

end Morphisms

omit [IsIntegral X] in
/-- Any two models of an excellent scheme are dominated by a third.  It is not needed below that the
third is regular. -/
theorem exists_hom_hom [IsNormal X] (hX : IsExcellentScheme X) (V V' : NormalModel X) :
    ∃ V'' : NormalModel X, Nonempty (V'' ⟶ V) ∧ Nonempty (V'' ⟶ V') := by
  obtain ⟨Y, _, _, g, g', _, _, hg, -, e⟩ :=
    exists_isNormal_isBirational_comp_eq hX V.ρ V'.ρ V.isBirational V'.isBirational
  have : IsReduced Y := isReduced_of_isNormal Y
  exact ⟨⟨Over.mk (g ≫ V.ρ), ‹_›, hg.isIntegral, inferInstanceAs (IsProper (g ≫ V.ρ)),
    hg.comp V.isBirational⟩, ⟨ObjectProperty.homMk (Over.homMk g)⟩,
      ⟨ObjectProperty.homMk (Over.homMk g' e.symm)⟩⟩

variable [X.IsSeparated] {V V' V'' : NormalModel X}

/-- If a prime divisor of `V'` is the birational transform of a prime divisor of `V`, then the two
have the same strict transform on every model which dominates both. -/
theorem IsBirationalTransform.strictTransform_eq {y : V.scheme} {y' : V'.scheme}
    (h : IsBirationalTransform y y') (p : V'' ⟶ V) (p' : V'' ⟶ V') :
    strictTransform (Hom.scheme p) (isBirational_scheme p) h.coheight_eq_one =
      strictTransform (Hom.scheme p') (isBirational_scheme p') h.coheight_eq_one' :=
  V''.localSubring_injective
    ((isBirationalTransform_strictTransform p h.coheight_eq_one).localSubring_eq.symm.trans
      (h.localSubring_eq.trans
        (isBirationalTransform_strictTransform p' h.coheight_eq_one').localSubring_eq))

section Transforms

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the first claim: a prime divisor and its
birational transform have the same coefficient in the canonical divisors.

Source statement: "If a prime divisor $P^\prime$ of $V^\prime$ is the birational transform of a
prime divisor $P$ of $V$, then $\operatorname{coeff}_{P^\prime}(K_{V^\prime}) =
\operatorname{coeff}_P(K_V)$." -/
@[paper Lan26m "lem:klt-models-transforms-canonical" "(coefficients)"]
theorem IsBirationalTransform.canonicalDivisor_apply_eq [IsNormal X] (hX : IsExcellentScheme X)
    {ω : quasiCoherentDerivedCategory X} (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {y : V.scheme} {y' : V'.scheme} (h : IsBirationalTransform y y') :
    canonicalDivisor V'.ρ V'.isBirational hω s y' =
      canonicalDivisor V.ρ V.isBirational hω s y := by
  obtain ⟨V'', ⟨p⟩, ⟨p'⟩⟩ := exists_hom_hom hX V V'
  rw [← canonicalDivisor_apply_strictTransform hω s p h.coheight_eq_one, h.strictTransform_eq p p',
    canonicalDivisor_apply_strictTransform]

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the second claim: the birational transform of
the canonical divisor to a model without new prime divisors is the canonical divisor.

Source statement: "If each prime divisor of $V^\prime$ is the birational transform of a prime
divisor of $V$, then the birational transform of $K_V$ is $K_{V^\prime}$." -/
@[paper Lan26m "lem:klt-models-transforms-canonical" "(canonical divisors)"]
theorem birationalTransform_canonicalDivisor [IsNormal X] (hX : IsExcellentScheme X)
    {ω : quasiCoherentDerivedCategory X} (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj)
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y') :
    V.birationalTransform V' (canonicalDivisor V.ρ V.isBirational hω s) =
      canonicalDivisor V'.ρ V'.isBirational hω s := by
  ext y'
  by_cases hy' : coheight y' = 1
  · obtain ⟨y, h⟩ := H y' hy'
    rw [birationalTransform_apply _ h, h.canonicalDivisor_apply_eq hX]
  · rw [birationalTransform_apply_eq_zero _ fun _ h ↦ hy' h.coheight_eq_one',
      canonicalDivisor_apply_eq_zero hω s V' hy']

omit [X.IsSeparated] in
/-- A prime divisor and its birational transform have the same coefficient in the divisor of a
rational function: this is the valuation in the common local ring. -/
theorem IsBirationalTransform.principalCycle_apply_eq {y : V.scheme} {y' : V'.scheme}
    (h : IsBirationalTransform y y') (f : X.GenericFunctions) :
    principalCycle (V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f) y' =
      principalCycle (V.ρ.genericPullback V.isBirational.isMaximallyDominating f) y := by
  rw [principalCycle_apply, principalCycle_apply]
  exact (Scheme.orderAt_genericPullback_eq_of_localSubring_eq V.isBirational V'.isBirational
    h.coheight_eq_one h.coheight_eq_one' h.localSubring_eq f).symm

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the third claim: the birational transform of
the divisor of a rational function to a model without new prime divisors is the divisor of that
function.  The rational functions on the models are the pullbacks of those on `X`.

Source statement: "In this case, the birational transform of $\operatorname{div}_V(f)$ is
$\operatorname{div}_{V^\prime}(f)$ for every nonzero $f \in K$."

It is not needed that `X` is normal. -/
@[paper Lan26m "lem:klt-models-transforms-canonical" "(divisors of functions)"]
theorem birationalTransform_principalCycle_of_forall
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y')
    (f : X.GenericFunctions) :
    V.birationalTransform V'
        (principalCycle (V.ρ.genericPullback V.isBirational.isMaximallyDominating f)) =
      principalCycle (V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f) := by
  ext y'
  by_cases hy' : coheight y' = 1
  · obtain ⟨y, h⟩ := H y' hy'
    rw [birationalTransform_apply _ h, h.principalCycle_apply_eq]
  · rw [birationalTransform_apply_eq_zero _ fun _ h ↦ hy' h.coheight_eq_one', principalCycle_apply,
      Scheme.orderAt_of_coheight_ne_one _ hy']

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (2), the last claim: birational transforms to a
model without new prime divisors preserve `ℚ`-linear equivalence.

Source statement: "Moreover, birational transforms from $V$ to $V^\prime$ then preserve
$\mathbb{Q}$-linear equivalence." -/
@[paper Lan26m "lem:klt-models-transforms-canonical" "(linear equivalence)"]
theorem isRatLinearlyEquivalent_birationalTransform [IsNormal X]
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y')
    {D D' : AlgebraicCycle V.scheme ℚ} (h : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent (V.birationalTransform V' D) (V.birationalTransform V' D') := by
  obtain ⟨r, g, hr, hg, hD⟩ := isRatLinearlyEquivalent_iff.1 h
  obtain ⟨f, rfl⟩ := V.ρ.surjective_genericPullback_of_isBirational V.isBirational g
  have hf (η : genericPoints X) : f η ≠ 0 := by
    obtain ⟨ξ, hξ, e⟩ := V.isBirational.bijOn.surjOn η.2
    obtain rfl : (⟨V.ρ ξ, V.isBirational.bijOn.mapsTo hξ⟩ : genericPoints X) = η := Subtype.ext e
    exact fun h0 ↦ hg ⟨ξ, hξ⟩ (by rw [Scheme.Hom.genericPullback_apply, h0, map_zero])
  refine isRatLinearlyEquivalent_iff.2 ⟨r,
    V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f, hr,
    V'.ρ.genericPullback_ne_zero _ hf, fun y' ↦ ?_⟩
  by_cases hy' : coheight y' = 1
  · obtain ⟨y, h⟩ := H y' hy'
    rw [birationalTransform_apply _ h, birationalTransform_apply _ h, hD, ← principalCycle_apply,
      ← principalCycle_apply, h.principalCycle_apply_eq]
  · have h0 (y : V.scheme) : ¬ IsBirationalTransform y y' := fun h ↦ hy' h.coheight_eq_one'
    rw [birationalTransform_apply_eq_zero _ h0, birationalTransform_apply_eq_zero _ h0,
      Scheme.orderAt_of_coheight_ne_one _ hy']
    simp

end Transforms

end AlgebraicGeometry.NormalModel
