/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic

/-!
# Birational transforms of divisors on normal models

Let `X` be an integral Noetherian scheme.  Along a morphism of models of `X`, the birational
transforms of prime divisors are the strict transforms.  The prime divisors of a model that are not
exceptional over `X` are the strict transforms of those of `X`.

## Main results

* `AlgebraicGeometry.NormalModel.isDiscreteValuationRing_and_isFractionRing_localSubring`: the local
  ring of a prime divisor is a discrete valuation ring of the function field.
* `AlgebraicGeometry.NormalModel.exists_isBirationalTransform_iff`: along a morphism of models, the
  birational transforms are the strict transforms.
* `AlgebraicGeometry.NormalModel.isBirationalTransform_strictTransform`: the strict transform is the
  birational transform.
* `AlgebraicGeometry.NormalModel.not_isExceptionalOverBase_iff`: the prime divisors that are not
  exceptional over `X` are the strict transforms of those of `X`.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.center_eq`: a birational transform has the
  same center.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.7,
  Remark 10.8 and Lemma 10.9.

## Tags

normal model, birational transform, strict transform, exceptional divisor, center
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}}

/-! ### Prime divisors that are not exceptional -/

/-- **Remark 10.8** (`rem:klt-models-center`), the first claim: a prime divisor of `V` is not
exceptional over `X` if and only if it is the strict transform of a prime divisor of `X`.

Source statement: "By \Cref{lem:vanishing-strict}, the prime divisors of $V$ which are not
exceptional over $X$ are the strict transforms $\rho^{-1}_\ast\Gamma$ of the prime divisors $\Gamma$
of $X$." -/
@[paper Lan26m "rem:klt-models-center"]
theorem not_isExceptionalOverBase_iff [IsNoetherian X] [IsNormal X] (V : NormalModel X)
    {y : V.scheme} (hy : coheight y = 1) : ¬ V.IsExceptionalOverBase y ↔
      ∃ (w : X) (hw : coheight w = 1), y = strictTransform V.ρ V.isBirational hw := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : coheight (V.ρ y) ≤ 1 := by
      by_contra h2
      exact h ⟨hy, Order.add_one_le_of_lt (not_le.1 h2)⟩
    have hU := mem_isoOpen_of_coheight_le_one V.ρ V.isBirational h1
    exact ⟨V.ρ y, (coheight_apply_of_isIso_restrict V.ρ _ hU).trans hy,
      eq_strictTransform _ _ _ rfl⟩
  · rintro ⟨w, hw, rfl⟩ ⟨-, h2⟩
    rw [apply_strictTransform, hw] at h2
    exact absurd h2 (by decide)

variable [IsIntegral X]

/-! ### The local ring of a prime divisor -/

/-- **Definition 10.7** (`def:klt-models-transforms`), the local ring: the local ring of a model at
the generic point of a prime divisor is a discrete valuation ring with the function field of `X` as
fraction field.

Source statement: "Let $V$ be a model and $P$ a prime divisor of $V$ with generic point $\eta$. Its
local ring $\mathcal{O}_{V,\eta}$ is a discrete valuation ring with fraction field $K$." -/
@[paper Lan26m "def:klt-models-transforms" "(local rings)"]
theorem isDiscreteValuationRing_and_isFractionRing_localSubring [IsNoetherian X] (V : NormalModel X)
    {y : V.scheme} (hy : coheight y = 1) :
    IsDiscreteValuationRing (V.localSubring y) ∧
      IsFractionRing (V.localSubring y) X.functionField := by
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hy
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (Scheme.Hom.stalkEquivLocalSubring V.isBirational y),
    Scheme.Hom.isFractionRing_localSubring V.isBirational y⟩

/-- **Remark 10.8** (`rem:klt-models-center`), the second claim: a prime divisor and its birational
transform have the same center.

Source statement: "If a prime divisor of a model is the birational transform of a prime divisor $P$
of $V$, then the two prime divisors have the same center." -/
@[paper Lan26m "rem:klt-models-center" "(centers)"]
theorem IsBirationalTransform.center_eq [X.IsSeparated] {V V' : NormalModel X} {y : V.scheme}
    {y' : V'.scheme} (h : IsBirationalTransform y y') : V'.center y' = V.center y := by
  refine Closeds.ext ?_
  rw [coe_center, coe_center, Scheme.Hom.apply_eq_apply_of_localSubring_eq V'.isBirational
    V.isBirational h.localSubring_eq.symm]

/-! ### Strict transforms -/

section Noetherian

variable [IsNoetherian X]

variable {V V' : NormalModel X} (ψ : V' ⟶ V)

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the third claim: along a morphism of models
`ψ : V' ⟶ V`, the strict transform of a prime divisor of `V` is its birational transform.

Source statement: "In this case, $\psi^{-1}_\ast P$ is the birational transform of $P$ for every
prime divisor $P$ of $V$." -/
@[paper Lan26m "lem:klt-models-transforms-unique" "(strict transforms)"]
theorem isBirationalTransform_strictTransform {y : V.scheme} (hy : coheight y = 1) :
    IsBirationalTransform y (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) where
  coheight_eq_one := hy
  coheight_eq_one' := coheight_strictTransform _ _ hy
  localSubring_eq := by
    have := isIso_stalkMap_strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy
    have h := Scheme.Hom.localSubring_comp_of_isIso_stalkMap (Hom.scheme ψ) V.ρ
      (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy)
    rw [apply_strictTransform] at h
    simp only [Hom.scheme_ρ] at h
    exact h.symm

/-- Along a morphism of models `ψ : V' ⟶ V`, the prime divisor `P'` is the birational transform of
`P` if and only if it is the strict transform of `P`. -/
theorem isBirationalTransform_iff_eq_strictTransform [X.IsSeparated] {y : V.scheme}
    (hy : coheight y = 1) {y' : V'.scheme} : IsBirationalTransform y y' ↔
      y' = strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy :=
  ⟨fun h ↦ h.unique' (isBirationalTransform_strictTransform ψ hy),
    fun h ↦ h ▸ isBirationalTransform_strictTransform ψ hy⟩

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the second claim: along a morphism of models
`ψ : V' ⟶ V`, the prime divisors of `V'` that are birational transforms of prime divisors of `V` are
the strict transforms.

Source statement: "If $\psi\colon V^\prime \to V$ is a morphism of models, then the prime divisors
of $V^\prime$ which are birational transforms of prime divisors of $V$ are the strict transforms
$\psi^{-1}_\ast P$." -/
@[paper Lan26m "lem:klt-models-transforms-unique"]
theorem exists_isBirationalTransform_iff [X.IsSeparated] {y' : V'.scheme} :
    (∃ y : V.scheme, IsBirationalTransform y y') ↔ ∃ (y : V.scheme) (hy : coheight y = 1),
      y' = strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy :=
  exists_congr fun _ ↦ ⟨fun h ↦ ⟨h.coheight_eq_one,
    (isBirationalTransform_iff_eq_strictTransform ψ _).1 h⟩,
      fun ⟨hy, h⟩ ↦ (isBirationalTransform_iff_eq_strictTransform ψ hy).2 h⟩

end Noetherian

/-! ### The birational transform of a divisor -/

section Cycle

variable [IsNoetherian X] [X.IsSeparated] {R : Type*} [Zero R]

variable {V V' : NormalModel X} (B : AlgebraicCycle V.scheme R)

theorem birationalTransform_apply {y : V.scheme} {y' : V'.scheme}
    (h : IsBirationalTransform y y') : V.birationalTransform V' B y' = B y := by
  have he : ∃ y : V.scheme, IsBirationalTransform y y' := ⟨y, h⟩
  exact (dite_eq_left he).trans (congrArg B (he.choose_spec.unique h))

theorem birationalTransform_apply_eq_zero {y' : V'.scheme}
    (h : ∀ y : V.scheme, ¬ IsBirationalTransform y y') : V.birationalTransform V' B y' = 0 :=
  dite_eq_right (not_exists.2 h)

end Cycle

end AlgebraicGeometry.NormalModel
