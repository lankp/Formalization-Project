/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.ConnectedFibers
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.CanonicalDivisor

/-!
# Discrepancies of prime divisors of models

## Main results

* `AlgebraicGeometry.NormalModel.coeff_eq_discrepancy`: the discrepancy is the coefficient of
  $K_{V''} - p^*(K_V + B)$ at the strict transform.
* `AlgebraicGeometry.NormalModel.discrepancy_eq_of_localSubring_eq`: it depends only on the local
  ring of the prime divisor.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.discrepancy_eq_neg`: the discrepancy of the
  birational transform of a prime divisor `P` of `V` is minus the coefficient of `B` at `P`.
* `AlgebraicGeometry.NormalModel.isKltPair_iff_forall_neg_one_lt_discrepancy`: the pair `(V, B)` is
  klt if and only if all discrepancies are greater than `-1`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.9 (3).

## Tags

discrepancy, model, klt pair, birational transform
-/

public section

open CategoryTheory Order Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [X.IsSeparated]
  {ω : quasiCoherentDerivedCategory X} (hX : IsExcellentScheme X) (hω : IsDualizingComplex ω.obj)
  (s : RationalSection ω.obj) {V V' V'' : NormalModel X} {B : AlgebraicCycle V.scheme ℚ}
  (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B))

/-- The number $a(F, V, B)$ is the coefficient of $K_{V''} - p^*(K_V + B)$ at the strict transform
of `F`. -/
theorem coeff_eq_discrepancy (p : V'' ⟶ V) (p' : V'' ⟶ V') {y : V'.scheme} (hy : coheight y = 1) :
    canonicalDivisor V''.ρ V''.isBirational hω s
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) -
        ratCartierPullback (Hom.scheme p) (isBirational_scheme p).isMaximallyDominating hB
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) =
      NormalModel.discrepancy hX hω s hB hy :=
  (existsUnique_coeff_eq hX hω s hB hy).choose_spec.1 V'' p p'

/-- The number $a(F, V, B)$ is the discrepancy of the strict transform of `F` for the morphism `p`
from a model `V''` to `V`. -/
theorem discrepancy_strictTransform_eq (p : V'' ⟶ V) (p' : V'' ⟶ V') {y : V'.scheme}
    (hy : coheight y = 1) :
    AlgebraicGeometry.discrepancy (Hom.scheme p) (isBirational_scheme p)
        (isDualizingComplex_properShriek V.ρ ω hω) (s.properShriek V.ρ V.isBirational hω) hB
        (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) =
      NormalModel.discrepancy hX hω s hB hy := by
  rw [← canonicalDivisor_sub_ratCartierPullback_apply, coeff_eq_discrepancy hX]

/-- The number $a(F, V, B)$ depends only on the local ring at the generic point of `F`. -/
theorem discrepancy_eq_of_localSubring_eq {V₁ V₂ : NormalModel X} {y₁ : V₁.scheme} {y₂ : V₂.scheme}
    (hy₁ : coheight y₁ = 1) (hy₂ : coheight y₂ = 1) (h : V₁.localSubring y₁ = V₂.localSubring y₂) :
    NormalModel.discrepancy hX hω s hB hy₁ = NormalModel.discrepancy hX hω s hB hy₂ := by
  obtain ⟨V₁', ⟨p₁⟩, ⟨p₁'⟩⟩ := exists_hom_hom hX V V₁
  obtain ⟨V₂', ⟨p₂⟩, ⟨p₂'⟩⟩ := exists_hom_hom hX V V₂
  rw [← coeff_eq_discrepancy hX hω s hB p₁ p₁', ← coeff_eq_discrepancy hX hω s hB p₂ p₂']
  exact coeff_eq_of_localSubring_eq hX hω s hB p₁ p₁' p₂ p₂' hy₁ hy₂ h

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the second claim: the discrepancy of the
birational transform of a prime divisor `P` of `V` is minus the coefficient of `B` at `P`.

Source statement: "If $F$ is the birational transform of a prime divisor $P$ of $V$, then
$a(F,V,B) = -\operatorname{coeff}_P(B)$."

It is not needed that `B` is effective. -/
@[paper Lan26m "lem:klt-models-transforms-discrepancy" "(birational transforms)"]
theorem IsBirationalTransform.discrepancy_eq_neg {y : V.scheme} {y' : V'.scheme}
    (h : IsBirationalTransform y y') :
    NormalModel.discrepancy hX hω s hB h.coheight_eq_one' = -B y := by
  obtain ⟨V'', ⟨p⟩, ⟨p'⟩⟩ := exists_hom_hom hX V V'
  rw [← discrepancy_strictTransform_eq hX hω s hB p p', ← h.strictTransform_eq p p']
  exact discrepancy_strictTransform _ _ _ _ hB h.coheight_eq_one

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the last claim: for an effective `ℚ`-divisor
`B`, the pair `(V, B)` is klt if and only if $a(F, V, B) > -1$ for every prime divisor `F` of every
model.

Source statement: "Moreover, the pair $(V,B)$ is klt if, and only if, $a(F,V,B) > -1$ for every
prime divisor $F$ of every model." -/
@[paper Lan26m "lem:klt-models-transforms-discrepancy"]
theorem isKltPair_iff_forall_neg_one_lt_discrepancy (hw : B.IsWeilDivisor) (h0 : 0 ≤ B) :
    IsKltPair B ↔ ∀ (V' : NormalModel X) (y : V'.scheme) (hy : coheight y = 1),
      -1 < NormalModel.discrepancy hX hω s hB hy := by
  rw [isKltPair_iff (isDualizingComplex_properShriek V.ρ ω hω)
    (s.properShriek V.ρ V.isBirational hω)]
  refine ⟨fun ⟨_, _, _, h⟩ V' y hy ↦ ?_, fun H ↦ ⟨hw, h0, hB, fun Y _ _ h _ hh y hy ↦ ?_⟩⟩
  · obtain ⟨V'', ⟨p⟩, ⟨p'⟩⟩ := exists_hom_hom hX V V'
    rw [← discrepancy_strictTransform_eq hX hω s hB p p']
    exact h _ _ _ _ (isBirationalTransform_strictTransform p' hy).coheight_eq_one'
  · have : IsReduced Y := isReduced_of_isNormal Y
    obtain ⟨V', p, e⟩ : ∃ (V' : NormalModel X) (p : V' ⟶ V),
        (⟨Y, h⟩ : Σ Y, Y ⟶ V.scheme) = ⟨V'.scheme, Hom.scheme p⟩ :=
      ⟨⟨Over.mk (h ≫ V.ρ), ‹_›, hh.isIntegral, inferInstanceAs (IsProper (h ≫ V.ρ)),
        hh.comp V.isBirational⟩, ObjectProperty.homMk (Over.homMk h), rfl⟩
    cases e
    have e : strictTransform (Hom.scheme (𝟙 V')) (isBirational_scheme (𝟙 V')) hy = y :=
      V'.localSubring_injective
        (isBirationalTransform_strictTransform (𝟙 V') hy).localSubring_eq.symm
    have hd := discrepancy_strictTransform_eq hX hω s hB p (𝟙 V') hy
    rw [e] at hd
    exact (H V' y hy).trans_eq hd.symm

end AlgebraicGeometry.NormalModel
