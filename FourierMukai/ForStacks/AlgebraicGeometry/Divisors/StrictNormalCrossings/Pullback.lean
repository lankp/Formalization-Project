/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Units
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.LocalEquation
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.StalkIdeal

/-!
# The pullback of a divisor with strict normal crossings support

Let `W` be regular, $\Delta = \sum_i d_iD_i$ a `ℚ`-divisor on `W` with strict normal crossings
support and $h \colon Y \to W$ a morphism.  Let `y` be a point of `Y` and $x_1, \dots, x_c$ a
regular system of parameters of $\mathcal{O}_{W,h(y)}$ which contains equations of the $D_i$ through
$h(y)$. Then the coefficient of $h^*\Delta$ at `y` is $\sum_k d_k v(x_k)$, where `v` is the order at
`y`, and $d_k = 0$ if $x_k$ is not the equation of a $D_i$.

## Main results

* `AlgebraicGeometry.ratCartierPullback_apply_eq_sum`: the coefficient of $h^*D$ at `y`, if `D` is a
  combination of divisors of rational functions near $h(y)$.
* `AlgebraicGeometry.exists_ratCartierPullback_apply_eq_sum`: the coefficient of $h^*\Delta$,
  if $\Delta$ has strict normal crossings support.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.

## Tags

strict normal crossings, ℚ-Cartier divisor, pullback
-/

public section

open CategoryTheory IsLocalRing Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W] [IsNoetherian W] [IsNormal Y]
  [IsLocallyNoetherian Y] (h : Y ⟶ W) (hh : IsMaximallyDominating h)

/-- The order of a product of powers of rational functions. -/
private theorem orderAt_prod_zpow {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]
    {ι : Type*} [Fintype ι] (ψ : ι → W.GenericFunctionsˣ) (N : ι → ℤ) (x : W) :
    W.orderAt ↑(∏ i, ψ i ^ N i) x = ∑ i, N i * W.orderAt (ψ i) x := by
  refine Multiplicative.ofAdd.injective ?_
  rw [← Scheme.orderAtHom_apply, map_prod, ofAdd_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Scheme.orderAtHom_apply, Scheme.orderAt_units_zpow]

/-- If the coefficients of `n D` at the points which specialize to `h y` are the orders of `ψ`, then
the coefficient of $n h^*D$ at `y` is the order of the pullback of `ψ`. -/
private theorem mul_ratCartierPullback_apply_eq_orderAt {D : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) (ψ : W.GenericFunctionsˣ) (n : ℤ) (y : Y)
    (h₁ : ∀ x : W, x ⤳ h y → n * D x = W.orderAt ψ x) : n * ratCartierPullback h hh hD y =
      Y.orderAt (Units.map (h.genericPullback hh).toMonoidHom ψ : Y.GenericFunctionsˣ) y := by
  obtain ⟨m, hm, hloc⟩ := id hD
  obtain ⟨U, φ, hU, hφ⟩ := hloc (h y)
  have h₂ := (isLocalEquation_ratCartierPullback h hh hD hφ).mul_apply_eq y hU
  obtain ⟨φ, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hφ.ne_zero
  have h₃ (x : W) (hx : x ⤳ h y) : W.orderAt ↑(φ ^ n) x = W.orderAt ↑(ψ ^ (m : ℤ)) x := by
    have h₄ := hφ.mul_apply_eq x (hx.mem_open U.isOpen hU)
    rw [Scheme.orderAt_units_zpow, Scheme.orderAt_units_zpow]
    have : (n : ℚ) * W.orderAt φ x = m * W.orderAt ψ x := by
      rw [← h₄, ← h₁ x hx]
      ring
    exact_mod_cast this
  have hne (θ : W.GenericFunctionsˣ) := Scheme.isUnit_iff_forall_ne_zero.1 θ.isUnit
  have h₅ : Y.orderAt (Units.map (h.genericPullback hh).toMonoidHom (φ ^ n)) y =
      Y.orderAt (Units.map (h.genericPullback hh).toMonoidHom (ψ ^ (m : ℤ))) y := le_antisymm
    (Scheme.orderAt_genericPullback_mono h hh (hne _) (hne _) y fun x _ hx ↦ (h₃ x hx).le)
    (Scheme.orderAt_genericPullback_mono h hh (hne _) (hne _) y fun x _ hx ↦ (h₃ x hx).ge)
  rw [map_zpow, map_zpow, Scheme.orderAt_units_zpow, Scheme.orderAt_units_zpow] at h₅
  have h₆ : (n : ℚ) * Y.orderAt (h.genericPullback hh φ) y =
      m * Y.orderAt (h.genericPullback hh ψ) y := by exact_mod_cast h₅
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hm.ne' : (m : ℚ) ≠ 0) (.trans ?_ h₆)
  rw [← h₂]
  ring

/-- **The coefficient of a pullback, from equations.**  If the coefficients of `D` at the points
which specialize to $h(y)$ are those of $\sum_i d_i \operatorname{div}(\psi_i)$ with rational
functions $\psi_i$ on `W`, then the coefficient of $h^*D$ at `y` is $\sum_i d_i v(\psi_i)$, where
`v` is the order at `y`. -/
theorem ratCartierPullback_apply_eq_sum {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D)
    {ι : Type*} [Fintype ι] (d : ι → ℚ) (ψ : ι → W.GenericFunctionsˣ) (y : Y)
    (hd : ∀ x : W, x ⤳ h y → D x = ∑ i, d i * W.orderAt (ψ i) x) :
    ratCartierPullback h hh hD y = ∑ i, d i * Y.orderAt (h.genericPullback hh (ψ i)) y := by
  obtain ⟨n, hn⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) d
  choose N hN using hn
  have hN' (i) : (N i : ℚ) = n * d i := (hN i).trans (zsmul_eq_mul _ _)
  have h₁ := mul_ratCartierPullback_apply_eq_orderAt h hh hD (∏ i, ψ i ^ N i) n y fun x hx ↦ by
    rw [orderAt_prod_zpow, hd x hx, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Int.cast_mul, hN', mul_assoc]
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero n)) (h₁.trans ?_)
  simp only [map_prod, map_zpow]
  rw [orderAt_prod_zpow, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Int.cast_mul, hN', mul_assoc]; rfl

/-- **The pullback of a divisor with strict normal crossings support.**  Let `W` be regular and let
the `ℚ`-divisor $\Delta$ have strict normal crossings support.  Then $\mathcal{O}_{W,h(y)}$ has a
regular system of parameters $x_1, \dots, x_c$ which contains an equation of each component of
$\Delta$ through $h(y)$: the parameter with index `e t` is the one of the component with generic
point `t`.  The coefficient of $h^*\Delta$ at `y` is $\sum_k d_k v(x_k)$, where `v` is the order at
`y`, and $d_k$ is the coefficient of the component with the equation $x_k$, and 0 if there is none.

The function $x_k$ is given here by a rational function $\psi_k$ on `W`, which has the same value at
the generic point of the component of `W` through $h(y)$. -/
theorem exists_ratCartierPullback_apply_eq_sum (hW : IsRegular W) {Δ : AlgebraicCycle W ℚ}
    (hΔ : IsRatCartier Δ) (hs : HasStrictNormalCrossingsSupport Δ.closedSupport) (y : Y) :
    ∃ (rs : List (W.presheaf.stalk (h y))) (e : {t : W // Δ t ≠ 0 ∧ t ⤳ h y} ↪ Fin rs.length),
      IsRegularSystemOfParametersList rs ∧ ∀ ψ : Fin rs.length → W.GenericFunctionsˣ,
        (∀ i, (ψ i : W.GenericFunctions) (W.componentGenericPoint (h y)) =
          W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes (h y)) (rs.get i)) →
        ratCartierPullback h hh hΔ y = ∑ i, Function.extend e (fun t ↦ Δ t.1) 0 i *
          Y.orderAt (h.genericPullback hh (ψ i)) y := by
  have hT (t) (ht : t ∈ {t | Δ t ≠ 0}) : coheight t = 1 := hΔ.isWeilDivisor ht
  obtain ⟨rs, e₀, hrs, he₀⟩ := (hasStrictNormalCrossingsSupport_iff hW hT
    (AlgebraicCycle.coe_closedSupport Δ)).1 hs (h y)
  let e : {t : W // Δ t ≠ 0 ∧ t ⤳ h y} ↪ Fin rs.length :=
    ⟨fun t ↦ e₀ ⟨⟨t.1, t.2.1⟩, t.2.2⟩, fun t t' htt ↦ by
      simpa [Subtype.ext_iff] using e₀.injective htt⟩
  have : Finite {t : W // Δ t ≠ 0 ∧ t ⤳ h y} := .of_injective e e.injective
  have := Fintype.ofFinite {t : W // Δ t ≠ 0 ∧ t ⤳ h y}
  refine ⟨rs, e, hrs, fun ψ hψ ↦ ratCartierPullback_apply_eq_sum h hh hΔ _ ψ y fun x hx ↦ ?_⟩
  have hord (t : {t : W // Δ t ≠ 0 ∧ t ⤳ h y}) := Scheme.orderAt_eq_one_and_eq_zero_of_comap_eq_span
    t.2.2 (hT _ t.2.1) ((stalk_vanishingIdeal_closure_eq_comap t.2.2).symm.trans
      (he₀ ⟨⟨t.1, t.2.1⟩, t.2.2⟩)) (hψ (e t))
  rw [← Fintype.sum_of_injective e e.injective (fun t ↦ Δ t.1 * W.orderAt (ψ (e t)) x) _
    (fun i hi ↦ by simp [Function.extend_apply' _ _ _ hi])
    (fun t ↦ by rw [e.injective.extend_apply])]
  by_cases h0 : Δ x = 0
  · rw [h0, Finset.sum_eq_zero fun t _ ↦ by
      rw [(hord t).2 x hx fun h' ↦ t.2.1 (h' ▸ h0), Int.cast_zero, mul_zero]]
  · rw [Finset.sum_eq_single ⟨x, h0, hx⟩ (fun t _ ht ↦ by
      rw [(hord t).2 x hx fun h' ↦ ht (Subtype.ext h'.symm), Int.cast_zero, mul_zero]) (by simp),
      (hord ⟨x, h0, hx⟩).1, Int.cast_one, mul_one]

end AlgebraicGeometry
