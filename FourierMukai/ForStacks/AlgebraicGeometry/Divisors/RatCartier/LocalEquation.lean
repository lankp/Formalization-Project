/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic

/-!
# The local equations of a `ℚ`-Cartier divisor

## Main results

* `AlgebraicGeometry.isRatCartier_iff_exists_isLocallyPrincipal`: a divisor is `ℚ`-Cartier if and
  only if a positive multiple is Cartier.
* `AlgebraicGeometry.existsUnique_ratCartierPullback`: the pullback of a `ℚ`-Cartier divisor is well
  defined.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (2).
-/

public section

open CategoryTheory TopologicalSpace Order Topology

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

theorem IsRatCartier.isWeilDivisor {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) :
    D.IsWeilDivisor := by
  obtain ⟨n, hn, h⟩ := hD
  intro x hx
  by_contra h1
  obtain ⟨U, ψ, hxU, hψ⟩ := h x
  have := hψ.mul_apply_eq x hxU
  rw [Scheme.orderAt_of_coheight_ne_one ψ h1, Int.cast_zero, mul_eq_zero] at this
  exact this.elim (by exact_mod_cast hn.ne') hx

/-- If $nD$ has integral coefficients, its local equations are the ones of the divisor `D`. -/
theorem isLocalEquation_one_toRat_iff {D : AlgebraicCycle W ℚ} {E : AlgebraicCycle W ℤ} {n : ℕ}
    (hE : E.toRat = n • D) {U : W.Opens} {ψ : W.GenericFunctions} :
    IsLocalEquation E.toRat 1 U ψ ↔ IsLocalEquation D n U ψ := by
  have e (x : W) : ((1 : ℕ) : ℚ) * E.toRat x = n * D x := by
    rw [hE, Nat.cast_one, one_mul]
    exact nsmul_eq_mul n (D x)
  exact ⟨fun h ↦ ⟨h.ne_zero, fun x hx ↦ (e x).symm.trans (h.mul_apply_eq x hx)⟩,
    fun h ↦ ⟨h.ne_zero, fun x hx ↦ (e x).trans (h.mul_apply_eq x hx)⟩⟩

/-- A divisor `D` is `ℚ`-Cartier if and only if some multiple $nD$ with $n > 0$ is Cartier. -/
theorem isRatCartier_iff_exists_isLocallyPrincipal {D : AlgebraicCycle W ℚ} :
    IsRatCartier D ↔ ∃ (n : ℕ) (E : AlgebraicCycle W ℤ), 0 < n ∧ E.toRat = n • D ∧
      E.IsLocallyPrincipal := by
  refine ⟨fun ⟨n, hn, h⟩ ↦ ?_, fun ⟨n, E, hn, hE, h⟩ ↦ ⟨n, hn, fun x ↦ ?_⟩⟩
  · have hE : (n • D).roundDown.toRat = n • D := by
      ext x
      obtain ⟨U, ψ, hx, hψ⟩ := h x
      have e : (n • D) x = (W.orderAt ψ x : ℚ) :=
        (nsmul_eq_mul n (D x)).trans (hψ.mul_apply_eq x hx)
      rw [AlgebraicCycle.toRat_apply, AlgebraicCycle.roundDown_apply, e, Int.floor_intCast]
    refine ⟨n, (n • D).roundDown, hn, hE, fun x ↦ ?_⟩
    obtain ⟨U, ψ, hx, hψ⟩ := h x
    exact ⟨U, ψ, hx, (isLocalEquation_one_toRat_iff hE).2 hψ⟩
  · obtain ⟨U, ψ, hx, hψ⟩ := h x
    exact ⟨U, ψ, hx, (isLocalEquation_one_toRat_iff hE).1 hψ⟩

/-- The divisor of a rational function is `ℚ`-Cartier. -/
theorem isRatCartier_principalCycle {f : W.GenericFunctions} (hf : ∀ η, f η ≠ 0) :
    IsRatCartier (principalCycle f).toRat :=
  ⟨1, one_pos, fun _ ↦ ⟨⊤, f, trivial, hf, fun x _ ↦ by simp⟩⟩

variable [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
  (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))

omit [IsLocallyNoetherian W] [IsLocallyNoetherian Y] in
theorem Scheme.Hom.genericPullback_ne_zero {ψ : W.GenericFunctions} (hψ : ∀ η, ψ η ≠ 0)
    (η : genericPoints Y) : h.genericPullback hh ψ η ≠ 0 :=
  Scheme.isUnit_iff_forall_ne_zero.1
    ((Scheme.isUnit_iff_forall_ne_zero.2 hψ).map (h.genericPullback hh)) η

/-- The pullbacks of two local equations of multiples of `D` have proportional orders. -/
theorem IsLocalEquation.mul_orderAt_genericPullback {D : AlgebraicCycle W ℚ} {n m : ℕ}
    {U V : W.Opens} {ψ φ : W.GenericFunctions} (hψ : IsLocalEquation D n U ψ)
    (hφ : IsLocalEquation D m V φ) {y : Y} (hU : h y ∈ U) (hV : h y ∈ V) :
    m * Y.orderAt (h.genericPullback hh ψ) y = n * Y.orderAt (h.genericPullback hh φ) y := by
  have h0 (k : ℕ) {θ : W.GenericFunctions} (hθ : ∀ η, θ η ≠ 0) : ∀ η, (θ ^ k) η ≠ 0 :=
    Scheme.isUnit_iff_forall_ne_zero.1 ((Scheme.isUnit_iff_forall_ne_zero.2 hθ).pow k)
  have key (x : W) (hx : x ⤳ h y) : W.orderAt (ψ ^ m) x = W.orderAt (φ ^ n) x := by
    rw [Scheme.orderAt_pow (hψ.ne_zero _), Scheme.orderAt_pow (hφ.ne_zero _)]
    have h1 := hψ.mul_apply_eq x (hx.mem_open U.isOpen hU)
    have h2 := hφ.mul_apply_eq x (hx.mem_open V.isOpen hV)
    have h3 : (m * W.orderAt ψ x : ℚ) = n * W.orderAt φ x := by rw [← h1, ← h2]; ring
    exact_mod_cast h3
  have e : Y.orderAt (h.genericPullback hh (ψ ^ m)) y =
      Y.orderAt (h.genericPullback hh (φ ^ n)) y := le_antisymm
    (Scheme.orderAt_genericPullback_mono h hh (h0 m hψ.ne_zero) (h0 n hφ.ne_zero) y
      fun x _ hx ↦ (key x hx).le)
    (Scheme.orderAt_genericPullback_mono h hh (h0 n hφ.ne_zero) (h0 m hψ.ne_zero) y
      fun x _ hx ↦ (key x hx).ge)
  rwa [map_pow, map_pow, Scheme.orderAt_pow (h.genericPullback_ne_zero hh hψ.ne_zero _),
    Scheme.orderAt_pow (h.genericPullback_ne_zero hh hφ.ne_zero _)] at e

/-- **Definition 9.2 (2)** (`def:vanishing-divisors`), the pullback of a `ℚ`-Cartier divisor.

Source statement: "Let $h\colon Y \to W$ be a morphism from a normal Noetherian scheme which maps
every generic point of $Y$ to a generic point of $W$.  The pullback $h^\ast D$ is the
$\mathbb{Q}$-divisor on $Y$ which is given on $|h|^{-1}(U)$ by
$\frac{1}{n}\operatorname{div}(h^\ast\psi)$.  It does not depend on $n$ and $\psi$."

There is exactly one divisor on `Y` which satisfies $n h^*D = \operatorname{div}(h^*\psi)$ on
$h^{-1}(U)$ for all `n`, `U` and `ψ` with $nD|_U = \operatorname{div}(\psi)$.  This includes the
independence of `n` and `ψ`.  The divisor $h^*D$ is named `AlgebraicGeometry.ratCartierPullback`. -/
@[paper Lan26m "def:vanishing-divisors" "(2, pullback)"]
theorem existsUnique_ratCartierPullback {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) :
    ∃! E : AlgebraicCycle Y ℚ, ∀ (n : ℕ) (U : W.Opens) (ψ : W.GenericFunctions),
      IsLocalEquation D n U ψ → IsLocalEquation E n (h ⁻¹ᵁ U) (h.genericPullback hh ψ) := by
  obtain ⟨n, hn, hloc⟩ := hD
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  choose U ψ hU hψ using hloc
  have key {m : ℕ} {V : W.Opens} {φ : W.GenericFunctions} (hφ : IsLocalEquation D m V φ) (w : W)
      {y : Y} (hw : h y ∈ U w) (hV : h y ∈ V) :
      m * ((Y.orderAt (h.genericPullback hh (ψ w)) y : ℚ) / n) =
        Y.orderAt (h.genericPullback hh φ) y := by
    have e := (hψ w).mul_orderAt_genericPullback h hh hφ hw hV
    rw [mul_div_assoc', div_eq_iff hn0, mul_comm (_ : ℚ) (n : ℚ)]
    exact_mod_cast e
  refine ⟨{ toFun := fun y ↦ (Y.orderAt (h.genericPullback hh (ψ (h y))) y : ℚ) / n
            supportWithinDomain' := Set.subset_univ _
            supportLocallyFiniteWithinDomain' := fun y _ ↦ ?_ }, fun m V φ hφ ↦ ?_, fun E hE ↦ ?_⟩
  · obtain ⟨t, ht, hfin⟩ :=
      Scheme.exists_mem_nhds_finite_support_orderAt (h.genericPullback hh (ψ (h y))) y
    refine ⟨t ∩ h ⁻¹ᵁ U (h y), Filter.inter_mem ht ((h ⁻¹ᵁ U (h y)).isOpen.mem_nhds (hU _)),
      hfin.subset fun z hz ↦ ⟨hz.1.1, fun h0 ↦ hz.2 ?_⟩⟩
    have e := key (hψ (h y)) (h z) (hU _) hz.1.2
    rw [h0, Int.cast_zero, mul_eq_zero] at e
    exact e.resolve_left hn0
  · exact ⟨h.genericPullback_ne_zero hh hφ.ne_zero, fun y hy ↦ key hφ (h y) (hU _) hy⟩
  · ext y
    exact (eq_div_iff hn0).2 ((mul_comm _ _).trans ((hE n _ _ (hψ (h y))).mul_apply_eq y (hU _)))

end AlgebraicGeometry
