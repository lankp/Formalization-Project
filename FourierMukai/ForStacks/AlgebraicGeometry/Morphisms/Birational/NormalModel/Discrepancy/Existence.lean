/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalSubring
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.CanonicalDivisor

/-!
# The discrepancy of a prime divisor of another model: existence

Let `V` be a model of `X` and `B` a `ℚ`-divisor on `V` such that $K_V + B$ is `ℚ`-Cartier.  For a
prime divisor `F` of a model `V'` and a model `V''` with morphisms `p` to `V` and `p'` to `V'`, the
coefficient of $K_{V''} - p^*(K_V + B)$ at the strict transform of `F` depends only on the local
ring at the generic point of `F`.

## Main results

* `AlgebraicGeometry.NormalModel.coeff_eq_of_localSubring_eq`: the statement above.
* `AlgebraicGeometry.NormalModel.existsUnique_coeff_eq`: hence there is exactly one number which is
  the coefficient for all choices of `V''`, `p` and `p'`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.9 (3).

## Tags

discrepancy, model, birational transform
-/

public section

open CategoryTheory Order Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}} [IsIntegral X]

/-- Consider models $V_1$ and $V_2$ with morphisms to a model `V`.  If the local rings at points of
$V_1$ and $V_2$ are the same subring of the function field of `X`, then they are the same subring of
the function field of `V`. -/
theorem localSubring_scheme_eq {V V₁ V₂ : NormalModel X} (p₁ : V₁ ⟶ V) (p₂ : V₂ ⟶ V)
    {z₁ : V₁.scheme} {z₂ : V₂.scheme} (h : V₁.localSubring z₁ = V₂.localSubring z₂) :
    (Hom.scheme p₁).localSubring z₁ = (Hom.scheme p₂).localSubring z₂ := by
  have key {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ V.scheme} [IsDominant g] {l : Y ⟶ X}
      [IsDominant l] (e : g ≫ V.ρ = l) (z : Y) :
      l.localSubring z = (g.localSubring z).comap (dominantFunctionFieldMap V.ρ) := by
    subst e
    exact Scheme.Hom.localSubring_comp g V.ρ z
  have hc := (key (Hom.scheme_ρ p₁) z₁).symm.trans (h.trans (key (Hom.scheme_ρ p₂) z₂))
  have hs := (Stacks.Chow.bijective_dominantFunctionFieldMap_of_isBirational V.ρ V.isBirational).2
  ext f
  obtain ⟨f, rfl⟩ := hs f
  exact SetLike.ext_iff.1 hc f

variable [IsNoetherian X] [IsNormal X] [X.IsSeparated] {ω : quasiCoherentDerivedCategory X}

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the first claim: the coefficient of
$K_{V''} - p^*(K_V + B)$ at the strict transform of a prime divisor `F` of `V'` depends only on the
local ring at the generic point of `F`.

Source statement: "Let $F$ be a prime divisor of $V^\prime$ and $B$ an effective
$\mathbb{Q}$-divisor on $V$ such that $K_V + B$ is $\mathbb{Q}$-Cartier. For morphisms
$p\colon V^{\prime\prime} \to V$ and $p^\prime\colon V^{\prime\prime} \to V^\prime$ from a model
$V^{\prime\prime}$, the coefficient of $K_{V^{\prime\prime}} - p^\ast(K_V + B)$ at
$(p^\prime)^{-1}_\ast F$ depends only on the local ring of $V^\prime$ at the generic point of $F$."

Two prime divisors $F_1$ and $F_2$ of models $V_1$ and $V_2$ are compared, with models $V'_1$ and
$V'_2$ which dominate them and `V`.  It is not needed that `B` is effective. -/
@[paper Lan26m "lem:klt-models-transforms-discrepancy" "(independence)"]
theorem coeff_eq_of_localSubring_eq (hX : IsExcellentScheme X) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {V V₁ V₂ V₁' V₂' : NormalModel X} {B : AlgebraicCycle V.scheme ℚ}
    (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B))
    (p₁ : V₁' ⟶ V) (p₁' : V₁' ⟶ V₁) (p₂ : V₂' ⟶ V) (p₂' : V₂' ⟶ V₂) {y₁ : V₁.scheme}
    {y₂ : V₂.scheme} (hy₁ : coheight y₁ = 1) (hy₂ : coheight y₂ = 1)
    (h : V₁.localSubring y₁ = V₂.localSubring y₂) :
    canonicalDivisor V₁'.ρ V₁'.isBirational hω s
          (strictTransform (Hom.scheme p₁') (isBirational_scheme p₁') hy₁) -
        ratCartierPullback (Hom.scheme p₁) (isBirational_scheme p₁).isMaximallyDominating hB
          (strictTransform (Hom.scheme p₁') (isBirational_scheme p₁') hy₁) =
      canonicalDivisor V₂'.ρ V₂'.isBirational hω s
          (strictTransform (Hom.scheme p₂') (isBirational_scheme p₂') hy₂) -
        ratCartierPullback (Hom.scheme p₂) (isBirational_scheme p₂).isMaximallyDominating hB
          (strictTransform (Hom.scheme p₂') (isBirational_scheme p₂') hy₂) := by
  have : V.scheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from V.ρ]; infer_instance⟩
  have h₁ := isBirationalTransform_strictTransform p₁' hy₁
  have h₂ := isBirationalTransform_strictTransform p₂' hy₂
  rw [canonicalDivisor_sub_ratCartierPullback_apply, canonicalDivisor_sub_ratCartierPullback_apply]
  exact discrepancy_eq_of_localSubring_eq
    (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType V.ρ |>.2 hX) _ _ _ _ _ _ hB
    h₁.coheight_eq_one' h₂.coheight_eq_one' (localSubring_scheme_eq p₁ p₂
      (h₁.localSubring_eq.symm.trans (h.trans h₂.localSubring_eq)))

/-- There is exactly one number which, for all morphisms `p` and `p'` from a model `V''` to `V` and
`V'`, is the coefficient of $K_{V''} - p^*(K_V + B)$ at the strict transform of a prime divisor of
`V'`. -/
theorem existsUnique_coeff_eq (hX : IsExcellentScheme X) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {V V' : NormalModel X} {B : AlgebraicCycle V.scheme ℚ}
    (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B)) {y : V'.scheme}
    (hy : coheight y = 1) :
    ∃! a : ℚ, ∀ (V'' : NormalModel X) (p : V'' ⟶ V) (p' : V'' ⟶ V'),
      canonicalDivisor V''.ρ V''.isBirational hω s
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) -
        ratCartierPullback (Hom.scheme p) (isBirational_scheme p).isMaximallyDominating hB
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) = a := by
  obtain ⟨V'', ⟨p⟩, ⟨p'⟩⟩ := exists_hom_hom hX V V'
  exact ⟨_, fun _ q q' ↦ coeff_eq_of_localSubring_eq hX hω s hB q q' p p' hy hy rfl,
    fun _ ha ↦ (ha V'' p p').symm⟩

end AlgebraicGeometry.NormalModel
