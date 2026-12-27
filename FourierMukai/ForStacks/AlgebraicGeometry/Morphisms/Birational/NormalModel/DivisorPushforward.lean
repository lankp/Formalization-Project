/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Support
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Basic

/-!
# Strict transforms and pushforwards of divisors on normal models

Let `ψ : V' ⟶ V` be a morphism of models of a separated integral Noetherian scheme `X`.  The strict
transform along `ψ` of a divisor on `V` is its birational transform on `V'`.  The pushforward
$\psi_*D$ of a divisor `D` on `V'` is the birational transform of `D` on `V`.  The pushforward of
the divisor of a rational function is the divisor of that function, and a `ℚ`-divisor on `V'` is
zero if it is `ℚ`-linearly equivalent to zero and has pushforward zero.

## Main results

* `AlgebraicGeometry.NormalModel.strictTransformCycle_eq_birationalTransform`: strict transforms are
  birational transforms.
* `AlgebraicGeometry.NormalModel.birationalTransform_apply_eq_strictTransform`: the coefficients of
  the pushforward.
* `AlgebraicGeometry.NormalModel.birationalTransform_principalCycle`: the pushforward of the divisor
  of a function.
* `AlgebraicGeometry.NormalModel.eq_zero_of_isRatLinearlyEquivalent_zero`: a `ℚ`-divisor which is
  `ℚ`-linearly equivalent to zero and has pushforward zero.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Notation 10.10 and
  Lemma 10.11.

## Tags

normal model, birational transform, strict transform, pushforward of divisors
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

/-- A birational morphism induces a surjection on rational functions. -/
theorem Scheme.Hom.surjective_genericPullback_of_isBirational {V W : Scheme.{u}} (h : V ⟶ W)
    (hh : IsBirational h) : Function.Surjective (h.genericPullback hh.bijOn.mapsTo) := by
  intro f
  have key (ξ : genericPoints W) : ∃ a : W.presheaf.stalk ξ.1, ∀ (η : genericPoints V)
      (e : h η.1 = ξ.1), h.stalkMap η.1 (W.presheaf.stalkSpecializes (specializes_of_eq e) a) =
        f η := by
    obtain ⟨ξ, hξ⟩ := ξ
    obtain ⟨η, hη, rfl⟩ := hh.bijOn.surjOn hξ
    have := hh.2 η hη
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (h.stalkMap η)).2 (f ⟨η, hη⟩)
    refine ⟨a, fun ⟨η', hη'⟩ e ↦ ?_⟩
    obtain rfl := hh.bijOn.injOn hη' hη e
    simpa using ha
  choose g hg using key
  refine ⟨g, funext fun η ↦ ?_⟩
  simpa using hg ⟨h η.1, hh.bijOn.mapsTo η.2⟩ η rfl

/-- The pullback of rational functions along a composition. -/
theorem Scheme.Hom.genericPullback_comp_apply {Y V W : Scheme.{u}} {h : Y ⟶ V} {k : V ⟶ W}
    {l : Y ⟶ W} (e : h ≫ k = l) (hh : Set.MapsTo h (genericPoints Y) (genericPoints V))
    (hk : Set.MapsTo k (genericPoints V) (genericPoints W))
    (hl : Set.MapsTo l (genericPoints Y) (genericPoints W)) (f : W.GenericFunctions) :
    h.genericPullback hh (k.genericPullback hk f) = l.genericPullback hl f := by
  subst e
  funext η
  simp only [Scheme.Hom.genericPullback_apply, Scheme.Hom.stalkMap_comp]
  rfl

/-- The pullback of a rational function without zeros and poles has no zeros and poles: the function
and its inverse are regular, so the function is a unit. -/
theorem Scheme.orderAt_genericPullback_eq_zero {Y W : Scheme.{u}} [IsNormal W]
    [IsLocallyNoetherian W] [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {f : W.GenericFunctions}
    (hf : ∀ η, f η ≠ 0) (h0 : ∀ x, W.orderAt f x = 0) (y : Y) :
    Y.orderAt (h.genericPullback hh f) y = 0 := by
  obtain ⟨u, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hf
  obtain ⟨s, hs⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg ⊤ (u : W.GenericFunctions)).2
    fun x _ _ ↦ (h0 x).ge
  obtain ⟨t, ht⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg ⊤
    (↑u⁻¹ : W.GenericFunctions)).2 fun x _ _ ↦ by rw [Scheme.orderAt_units_inv, h0, neg_zero]
  have hst : s * t = 1 := Scheme.eq_of_forall_germ_genericPoints_eq fun η hη ↦ by
    rw [map_mul, map_one, hs η hη, ht η hη]
    exact congrFun u.mul_inv η
  have hu : IsUnit (h.app ⊤ s) := (IsUnit.of_mul_eq_one t hst).map _
  have hyU : y ∈ h ⁻¹ᵁ ⊤ := trivial
  have hy : IsUnit (Y.presheaf.germ (h ⁻¹ᵁ ⊤) y hyU (h.app ⊤ s)) :=
    hu.map (Y.presheaf.germ (h ⁻¹ᵁ ⊤) y hyU).hom
  refine Scheme.orderAt_eq_zero_of_isUnit hy ?_
  rw [Y.presheaf.germ_stalkSpecializes_apply]
  exact h.germ_app_eq_genericPullback hh hs _ _

namespace NormalModel

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [X.IsSeparated] {V' V : NormalModel X}

/-- Along a morphism of models, the strict transform of a Weil divisor is its birational
transform. -/
theorem strictTransformCycle_eq_birationalTransform {R : Type*} [Zero R] (ψ : V' ⟶ V)
    {D : AlgebraicCycle V.scheme R} (hD : D.IsWeilDivisor) :
    strictTransformCycle (Hom.scheme ψ) D = V.birationalTransform V' D := by
  ext y'
  by_cases h : ∃ y : V.scheme, IsBirationalTransform y y'
  · obtain ⟨y, hy⟩ := h
    have e := (isBirationalTransform_iff_eq_strictTransform ψ hy.coheight_eq_one).1 hy
    rw [birationalTransform_apply D hy, e, strictTransformCycle_apply_of_mem _ _
      (apply_strictTransform_mem_isoOpen _ _ _), apply_strictTransform]
  · rw [birationalTransform_apply_eq_zero D (not_exists.1 h)]
    by_cases hU : Hom.scheme ψ y' ∈ (Hom.scheme ψ).isoOpen
    · rw [strictTransformCycle_apply_of_mem _ _ hU]
      by_contra h0
      refine h ⟨_, (isBirationalTransform_iff_eq_strictTransform ψ (hD h0)).2
        (eq_strictTransform _ _ _ rfl)⟩
    · exact strictTransformCycle_apply_of_notMem _ _ hU

/-- The structure morphism of a model, as a morphism to `X` as a model of itself. -/
def toSelf [IsNormal X] (V : NormalModel X) : V ⟶ self X :=
  ObjectProperty.homMk (Over.homMk V.ρ)

/-- **Notation 10.10** (`not:klt-models-push`), the divisor $\Delta_V$: the strict transform of a
divisor on `X` is its birational transform.  Here `self X` is `X` as a model of itself.

Source statement: "For a $\mathbb{Q}$-divisor $\Delta$ on $X$ and a model $V$, we write
$\Delta_V := \rho^{-1}_\ast\Delta$ for its strict transform. By [Lemma 10.9 (1)], it is the
birational transform of $\Delta$." -/
@[paper Lan26m "not:klt-models-push" "(strict transforms)"]
theorem strictTransformCycle_ρ_eq_birationalTransform [IsNormal X] (V : NormalModel X)
    {Δ : AlgebraicCycle X ℚ} (hΔ : Δ.IsWeilDivisor) :
    strictTransformCycle V.ρ Δ = (self X).birationalTransform V Δ :=
  strictTransformCycle_eq_birationalTransform V.toSelf hΔ

/-- **Notation 10.10** (`not:klt-models-push`), the pushforward $\psi_*D$: the coefficient at `P` of
the birational transform of `D` on `V` is the coefficient of `D` at the strict transform of `P`.

Source statement: "For a $\mathbb{Q}$-divisor $D$ on $V^\prime$, denote by $\psi_\ast D$ the
$\mathbb{Q}$-divisor on $V$ with
$\operatorname{coeff}_P(\psi_\ast D) = \operatorname{coeff}_{\psi^{-1}_\ast P}(D)$ for every prime
divisor $P$ of $V$. By [Lemma 10.9 (1)], it is the birational transform of $D$."

The divisor $\psi_*D$ is `V'.birationalTransform V D`, by this theorem. -/
@[paper Lan26m "not:klt-models-push"]
theorem birationalTransform_apply_eq_strictTransform {R : Type*} [Zero R] (ψ : V' ⟶ V)
    (D : AlgebraicCycle V'.scheme R) {y : V.scheme} (hy : coheight y = 1) :
    V'.birationalTransform V D y =
      D (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) :=
  birationalTransform_apply D (isBirationalTransform_strictTransform ψ hy).symm

/-- The pushforward of the divisor of a rational function on `V`. -/
theorem birationalTransform_principalCycle_genericPullback (ψ : V' ⟶ V)
    (f : V.scheme.GenericFunctions) :
    V'.birationalTransform V (principalCycle
      ((Hom.scheme ψ).genericPullback (isBirational_scheme ψ).bijOn.mapsTo f)) =
        principalCycle f := by
  ext y
  by_cases hy : coheight y = 1
  · have := isIso_stalkMap_strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy
    rw [birationalTransform_apply_eq_strictTransform ψ _ hy, principalCycle_apply,
      Scheme.orderAt_genericPullback, apply_strictTransform, principalCycle_apply]
  · rw [birationalTransform_apply_eq_zero _ fun _ h ↦ hy h.coheight_eq_one', principalCycle_apply,
      Scheme.orderAt_of_coheight_ne_one _ hy]

/-- **Lemma 10.11** (`lem:klt-models-push`), (1), the second equality: the pushforward of the
divisor of a rational function is the divisor of that function.  The rational functions on the
models are the pullbacks of those on `X`.

Source statement: "Moreover, $\psi_\ast\operatorname{div}_{V^\prime}(f) = \operatorname{div}_V(f)$
for every nonzero $f \in K$." -/
@[paper Lan26m "lem:klt-models-push-push" "(divisors of functions)"]
theorem birationalTransform_principalCycle (ψ : V' ⟶ V) (f : X.GenericFunctions) :
    V'.birationalTransform V
        (principalCycle (V'.ρ.genericPullback V'.isBirational.bijOn.mapsTo f)) =
      principalCycle (V.ρ.genericPullback V.isBirational.bijOn.mapsTo f) := by
  rw [← birationalTransform_principalCycle_genericPullback ψ]
  rw [Scheme.Hom.genericPullback_comp_apply (Hom.scheme_ρ ψ)]

/-- **Lemma 10.11** (`lem:klt-models-push`), (2): a `ℚ`-divisor on `V'` which is `ℚ`-linearly
equivalent to zero and has pushforward zero is zero.

Source statement: "Let $\Xi$ be a $\mathbb{Q}$-divisor on $V^\prime$ such that
$\Xi \sim_{\mathbb{Q}} 0$ and $\psi_\ast\Xi = 0$. Then $\Xi = 0$." -/
@[paper Lan26m "lem:klt-models-push-zero"]
theorem eq_zero_of_isRatLinearlyEquivalent_zero (ψ : V' ⟶ V) {Ξ : AlgebraicCycle V'.scheme ℚ}
    (h : IsRatLinearlyEquivalent Ξ 0) (h0 : V'.birationalTransform V Ξ = 0) : Ξ = 0 := by
  obtain ⟨r, f, hr, hf, hΞ⟩ := isRatLinearlyEquivalent_iff.1 h
  obtain ⟨g, rfl⟩ :=
    (Hom.scheme ψ).surjective_genericPullback_of_isBirational (isBirational_scheme ψ) f
  have hg (y : V.scheme) : V.scheme.orderAt g y = 0 := by
    rw [← principalCycle_apply, ← birationalTransform_principalCycle_genericPullback ψ]
    by_cases hy : coheight y = 1
    · rw [birationalTransform_apply_eq_strictTransform ψ _ hy, principalCycle_apply]
      have h1 := hΞ (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy)
      rw [← birationalTransform_apply_eq_strictTransform ψ Ξ hy, h0] at h1
      simpa using h1.symm
    · exact birationalTransform_apply_eq_zero _ fun _ h ↦ hy h.coheight_eq_one'
  have hg0 (η) : g η ≠ 0 := by
    obtain ⟨η', hη', e⟩ := (isBirational_scheme ψ).bijOn.surjOn η.2
    obtain ⟨η, hη⟩ := η
    subst e
    exact fun h ↦ hf ⟨η', hη'⟩ (by rw [Scheme.Hom.genericPullback_apply, h, map_zero])
  ext y'
  have h1 := hΞ y'
  rw [Scheme.orderAt_genericPullback_eq_zero _ _ hg0 hg, Int.cast_zero, mul_eq_zero] at h1
  simpa [hr.ne'] using h1

end NormalModel

end AlgebraicGeometry
