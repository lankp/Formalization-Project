/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic

/-!
# Properties of the pullback of a `ℚ`-Cartier divisor

## Main results

* `AlgebraicGeometry.isLocalEquation_ratCartierPullback`: the local equations of the pullback.
* `AlgebraicGeometry.isRatCartier_ratCartierPullback`: the pullback is `ℚ`-Cartier.
* `AlgebraicGeometry.ratCartierPullback_nonneg`: the pullback of an effective divisor is effective.
* `AlgebraicGeometry.closedSupport_ratCartierPullback_subset`: the support of the pullback.
* `AlgebraicGeometry.ratCartierPullback_apply_of_isIso_stalkMap`: the coefficients at the points
  where the morphism induces an isomorphism of the local rings.
* `AlgebraicGeometry.ratCartierPullback_strictTransform`: the coefficient at a strict transform.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (2) and
  Lemma 9.6.
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [IsNormal Y]
  [IsLocallyNoetherian Y] (h : Y ⟶ W) (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))
  {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D)

/-- If $nD|_U = \operatorname{div}(\psi)$, then $n h^*D = \operatorname{div}(h^*\psi)$ on
$h^{-1}(U)$. -/
theorem isLocalEquation_ratCartierPullback {n : ℕ} {U : W.Opens} {ψ : W.GenericFunctions}
    (hψ : IsLocalEquation D n U ψ) :
    IsLocalEquation (ratCartierPullback h hh hD) n (h ⁻¹ᵁ U) (h.genericPullback hh ψ) :=
  (existsUnique_ratCartierPullback h hh hD).choose_spec.1 n U ψ hψ

/-- The pullback of a `ℚ`-Cartier divisor is `ℚ`-Cartier. -/
theorem isRatCartier_ratCartierPullback : IsRatCartier (ratCartierPullback h hh hD) := by
  obtain ⟨n, hn, hloc⟩ := id hD
  refine ⟨n, hn, fun y ↦ ?_⟩
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  exact ⟨h ⁻¹ᵁ U, _, hU, isLocalEquation_ratCartierPullback h hh hD hψ⟩

/-- If the coefficients of `D` at the points which specialize to `h y` are nonnegative, then so is
the coefficient of the pullback at `y`. -/
theorem ratCartierPullback_apply_nonneg {y : Y} (h₀ : ∀ x : W, x ⤳ h y → 0 ≤ D x) :
    0 ≤ ratCartierPullback h hh hD y := by
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  have h1 := Scheme.orderAt_genericPullback_mono h hh (f := 1) (g := ψ)
    (Scheme.isUnit_iff_forall_ne_zero.1 isUnit_one) hψ.ne_zero y fun x _ hx ↦ by
      have h2 := hψ.mul_apply_eq x (hx.mem_open U.isOpen hU)
      have h3 : (0 : ℚ) ≤ W.orderAt ψ x := h2 ▸ mul_nonneg n.cast_nonneg (h₀ x hx)
      rw [Scheme.orderAt_one]
      exact_mod_cast h3
  rw [map_one, Scheme.orderAt_one] at h1
  have h4 := (isLocalEquation_ratCartierPullback h hh hD hψ).mul_apply_eq y hU
  have h5 : (0 : ℚ) ≤ n * ratCartierPullback h hh hD y := h4 ▸ (by exact_mod_cast h1)
  exact nonneg_of_mul_nonneg_right h5 (by exact_mod_cast hn)

/-- **Definition 9.2 (2)** (`def:vanishing-divisors`), effective divisors.

Source statement: "Moreover, if $D$ is effective, then so is $h^\ast D$." -/
@[paper Lan26m "def:vanishing-divisors" "(2, effective divisors)"]
theorem ratCartierPullback_nonneg (h₀ : 0 ≤ D) : 0 ≤ ratCartierPullback h hh hD :=
  fun _ ↦ ratCartierPullback_apply_nonneg h hh hD fun x _ ↦ h₀ x

/-- **Definition 9.2 (2)** (`def:vanishing-divisors`), the support of the pullback.

Source statement: "Its support is contained in $|h|^{-1}(\operatorname{Supp}(D))$."

The print says this for effective `D`; it holds for every `ℚ`-Cartier divisor. -/
@[paper Lan26m "def:vanishing-divisors" "(2, support)"]
theorem closedSupport_ratCartierPullback_subset :
    ((ratCartierPullback h hh hD).closedSupport : Set Y) ⊆ h ⁻¹' D.closedSupport := by
  refine closure_minimal (fun y hy ↦ ?_) (D.closedSupport.isClosed.preimage h.continuous)
  by_contra hyD
  have h0 (x : W) (hx : x ⤳ h y) : D x = 0 := by
    by_contra hne
    exact hyD (AlgebraicCycle.mem_closedSupport_iff.2 ⟨x, hne, hx⟩)
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  have h1 (x : W) (hx : x ⤳ h y) : W.orderAt ψ x = 0 := by
    have h2 := hψ.mul_apply_eq x (hx.mem_open U.isOpen hU)
    rw [h0 x hx, mul_zero] at h2
    exact_mod_cast h2.symm
  have hu := Scheme.isUnit_iff_forall_ne_zero.1 (isUnit_one (M := W.GenericFunctions))
  have h3 := le_antisymm
    (Scheme.orderAt_genericPullback_mono h hh hψ.ne_zero hu y fun x _ hx ↦ by simp [h1 x hx])
    (Scheme.orderAt_genericPullback_mono h hh hu hψ.ne_zero y fun x _ hx ↦ by simp [h1 x hx])
  rw [map_one, Scheme.orderAt_one] at h3
  have h4 := (isLocalEquation_ratCartierPullback h hh hD hψ).mul_apply_eq y hU
  rw [h3, Int.cast_zero, mul_eq_zero] at h4
  exact hy (h4.resolve_left (by exact_mod_cast hn.ne'))

/-- At a point where `h` induces an isomorphism of the local rings, the coefficient of the pullback
is the coefficient at the image. -/
theorem ratCartierPullback_apply_of_isIso_stalkMap (y : Y) [IsIso (h.stalkMap y)] :
    ratCartierPullback h hh hD y = D (h y) := by
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  have h1 := (isLocalEquation_ratCartierPullback h hh hD hψ).mul_apply_eq y hU
  rw [Scheme.orderAt_genericPullback h hh ψ y, ← hψ.mul_apply_eq (h y) hU] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h1

/-- **Lemma 9.6** (`lem:vanishing-strict`), the pullback of a divisor along a proper birational
morphism.

Source statement: "If $Y$ is normal, then $\operatorname{coeff}_{h^{-1}_\ast P}(h^\ast D) =
\operatorname{coeff}_P(D)$ for every prime divisor $P$ of $W$ and every $\mathbb{Q}$-Cartier divisor
$D$ on $W$." -/
@[paper Lan26m "lem:vanishing-strict" "(coefficients of the pullback)"]
theorem ratCartierPullback_strictTransform {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W]
    [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) {w : W} (hw : coheight w = 1) :
    ratCartierPullback h hh.bijOn.mapsTo hD (strictTransform h hh hw) = D w := by
  have := isIso_stalkMap_strictTransform h hh hw
  rw [ratCartierPullback_apply_of_isIso_stalkMap, apply_strictTransform]

end AlgebraicGeometry
