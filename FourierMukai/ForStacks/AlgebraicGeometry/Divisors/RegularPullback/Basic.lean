/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Regular
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Units
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.LocalEquation
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero

/-!
# Pullback of divisors along regular morphisms

The pullback of `AlgebraicGeometry.AlgebraicCycle.regularPullback` commutes with changes of the
coefficients, such as rounding, and it agrees with the pullback of `ℚ`-Cartier divisors.  On a
regular scheme every `ℚ`-divisor is `ℚ`-Cartier, which computes its pullback.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.regularPullback_mapRange`: changes of the coefficients.
* `AlgebraicGeometry.AlgebraicCycle.finite_support_regularPullback`: finiteness.
* `AlgebraicGeometry.Scheme.Hom.IsRegular.orderAt_genericPullback`: orders of rational functions are
  unchanged at the points of codimension one over points of codimension one.
* `AlgebraicGeometry.ratCartierPullback_eq_regularPullback`: the two pullbacks agree.
* `AlgebraicGeometry.ratCartierPullback_apply_of_isRegular`,
  `AlgebraicGeometry.roundUp_ratCartierPullback_of_isRegular`: divisors on regular schemes.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.27 and Remark
  9.29.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00HS, 00PD and 0GMC.
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

namespace AlgebraicCycle

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

open scoped Classical in
/-- The coefficient of the pullback at a point. -/
theorem regularPullback_apply {R : Type*} [Zero R] (hp : p.IsRegular) (D : AlgebraicCycle Y R)
    (x : X) :
    D.regularPullback hp x = if coheight x = 1 ∧ coheight (p x) = 1 then D (p x) else 0 := rfl

/-- The pullback is supported at points of codimension one. -/
theorem isWeilDivisor_regularPullback {R : Type*} [Zero R] (hp : p.IsRegular)
    (D : AlgebraicCycle Y R) : (D.regularPullback hp).IsWeilDivisor := by
  classical
  intro x hx
  rw [Function.mem_support, regularPullback_apply, ite_ne_right_iff] at hx
  exact hx.1.1

/-- **The pullback commutes with changes of the coefficients.** -/
theorem regularPullback_mapRange {R T : Type*} [Zero R] [Zero T] (hp : p.IsRegular)
    (D : AlgebraicCycle Y R) (φ : R → T) (hφ : φ 0 = 0) :
    AlgebraicCycle.regularPullback hp (D.mapRange φ hφ) =
      Function.locallyFinsuppWithin.mapRange φ hφ (D.regularPullback hp) := by
  classical
  ext x
  change ite _ (φ (D (p x))) 0 = φ (D.regularPullback hp x)
  rw [regularPullback_apply, apply_ite φ, hφ]

/-- The pullback of the round-up of a divisor is the round-up of the pullback. -/
theorem roundUp_regularPullback (hp : p.IsRegular) (D : AlgebraicCycle Y ℚ) :
    (D.regularPullback hp).roundUp = D.roundUp.regularPullback hp :=
  (regularPullback_mapRange hp D _ _).symm

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), finiteness.

Source statement: "Next, let $D$ be a $\mathbb{Q}$-divisor on $W$.  [...]  Thus, only finitely many
coefficients of $p^\ast D$ are nonzero."

That $|p|^{-1}(\operatorname{Supp}(D))$ contains no generic point of $W^\prime$ and that the prime
divisors contained in it are irreducible components of it is
`AlgebraicGeometry.finite_setOf_coheight_eq_one_and_mem`; this enters in the definition of the
pullback. -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(finiteness)"]
theorem finite_support_regularPullback {R : Type*} [Zero R] [CompactSpace X] (hp : p.IsRegular)
    (D : AlgebraicCycle Y R) : (D.regularPullback hp).support.Finite :=
  finite_support_of_compactSpace _

end AlgebraicCycle

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), generic points.

Source statement: "Since $p$ is flat, it maps generic points of $W^\prime$ to generic points of
$W$."

This is AxiomMath's `AlgebraicGeometry.mem_genericPoints_of_flat` ([Stacks, Tag 0GMC]). -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(generic points)"]
theorem Scheme.Hom.IsRegular.mapsTo_genericPoints (hp : p.IsRegular) :
    Set.MapsTo p (genericPoints X) (genericPoints Y) :=
  have := hp.flat
  fun _ ↦ mem_genericPoints_of_flat p

namespace Scheme

variable [IsNormal X] [IsNormal Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (hh : Set.MapsTo p (genericPoints X) (genericPoints Y))

include hh

omit [IsNormal X] [IsNormal Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
/-- If the element `a` of the local ring at `p x` is the germ of the rational function `ψ`, then its
image in the local ring at `x` is the germ of the pullback of `ψ`. -/
theorem stalkSpecializes_stalkMap_eq_genericPullback {ψ : Y.GenericFunctions} {x : X}
    {η : genericPoints X} (h : (η : X) ⤳ x) {a : Y.presheaf.stalk (p x)}
    (h' : Y.presheaf.stalkSpecializes (h.map p.continuous) a = ψ ⟨p η, hh η.2⟩) :
    X.presheaf.stalkSpecializes h (p.stalkMap x a) = p.genericPullback hh ψ η := by
  rw [Hom.genericPullback_apply, ← h']
  exact (p.stalkSpecializes_stalkMap_apply _ x h a).symm

omit [IsLocallyNoetherian Y] in
/-- The pullback of a rational function has order zero at a point over a generic point. -/
theorem orderAt_genericPullback_eq_zero_of_coheight_eq_zero {ψ : Y.GenericFunctions}
    (hψ : ∀ ξ, ψ ξ ≠ 0) {x : X} (hx : coheight (p x) = 0) :
    X.orderAt (p.genericPullback hh ψ) x = 0 := by
  have hξ : p x ∈ genericPoints Y := mem_genericPoints_iff_coheight_eq_zero.2 hx
  have h := X.componentGenericPoint_specializes x
  have hu := p.isUnit_stalkMap_of_coheight_eq_zero x hx (hψ ⟨p x, hξ⟩)
  have h' := stalkSpecializes_apply_eq ψ (η := ⟨_, hh (X.componentGenericPoint x).2⟩)
    (ξ := ⟨p x, hξ⟩) (h.map p.continuous)
  exact orderAt_eq_zero_of_isUnit_of_specializes h hu
    (stalkSpecializes_stalkMap_eq_genericPullback hh h h')

/-- **Orders are unchanged by a regular morphism** at a point of codimension one over a point of
codimension one, since uniformizers pull back to uniformizers and units to units. -/
theorem Hom.IsRegular.orderAt_genericPullback (hp : p.IsRegular) (ψ : Y.GenericFunctionsˣ) {x : X}
    (hx : coheight x = 1) (hx' : coheight (p x) = 1) :
    X.orderAt (p.genericPullback hh ψ) x = Y.orderAt ψ (p x) := by
  have h := X.componentGenericPoint_specializes x
  obtain ⟨θ, ϖ, hϖ, hθ⟩ := exists_units_irreducible_stalkSpecializes_eq
    (η := ⟨_, hh (X.componentGenericPoint x).2⟩) (h.map p.continuous) hx'
  have hθ₁ : Y.orderAt θ (p x) = 1 := orderAt_eq_one_of_irreducible _ hx' hϖ hθ
  have hθ₂ : X.orderAt (p.genericPullback hh θ) x = 1 :=
    orderAt_eq_one_of_irreducible h hx (hp.irreducible_stalkMap hx hx' hϖ)
      (stalkSpecializes_stalkMap_eq_genericPullback hh h hθ)
  set k := Y.orderAt ψ (p x)
  have hφ : Y.orderAt ↑(ψ * θ ^ (-k)) (p x) = 0 := by
    rw [orderAt_units_mul, orderAt_units_zpow, hθ₁, mul_one, add_neg_cancel]
  obtain ⟨a, ha, h₁⟩ := exists_isUnit_stalkSpecializes_eq
    (η := ⟨_, hh (X.componentGenericPoint x).2⟩) (h.map p.continuous) hx' _ hφ
  let P := Units.map (p.genericPullback hh : Y.GenericFunctions →* X.GenericFunctions)
  have h₂ : X.orderAt ↑(P (ψ * θ ^ (-k))) x = 0 :=
    orderAt_eq_zero_of_isUnit_of_specializes h (ha.map _)
      (stalkSpecializes_stalkMap_eq_genericPullback hh h h₁)
  rw [map_mul, map_zpow, orderAt_units_mul, orderAt_units_zpow] at h₂
  have h₃ : X.orderAt ↑(P θ) x = 1 := hθ₂
  have h₄ : X.orderAt ↑(P ψ) x = k := by linarith [h₃ ▸ h₂]
  exact h₄

end Scheme

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the two pullbacks agree.

Source statement: "Hence, for a $\mathbb{Q}$-Cartier divisor $D$ on $W$, the divisor $p^\ast D$ of
\Cref{def:vanishing-regular-pullback} is the pullback of
\Cref{def:vanishing-divisors}\eqref{def:vanishing-divisors-cartier}."

The hypothesis `hh` holds by `AlgebraicGeometry.Scheme.Hom.IsRegular.mapsTo_genericPoints`. -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(Q-Cartier divisors)"]
theorem ratCartierPullback_eq_regularPullback [IsNormal X] [IsNormal Y] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (hp : p.IsRegular)
    (hh : Set.MapsTo p (genericPoints X) (genericPoints Y)) {D : AlgebraicCycle Y ℚ}
    (hD : IsRatCartier D) : ratCartierPullback p hh hD = D.regularPullback hp := by
  classical
  ext x
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (p x)
  have h₁ := (isLocalEquation_ratCartierPullback p hh hD hψ).mul_apply_eq x hU
  obtain ⟨ψ, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hψ.ne_zero
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') (h₁.trans ?_)
  rw [AlgebraicCycle.regularPullback_apply]
  split_ifs with hx
  · rw [hψ.mul_apply_eq _ hU, hp.orderAt_genericPullback hh ψ hx.1 hx.2]
  · rw [mul_zero, Int.cast_eq_zero]
    by_cases hx' : coheight x = 1
    swap
    · exact Scheme.orderAt_of_coheight_ne_one _ hx'
    have h₀ := (hp.coheight_eq_one_or_eq_zero hx').resolve_left fun h ↦ hx ⟨hx', h.1⟩
    exact Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero hh hψ.ne_zero h₀

/-! ### Divisors on regular schemes -/

section Regular

variable [IsNormal X] [IsNormal Y] [IsLocallyNoetherian X] [IsNoetherian Y] (hp : p.IsRegular)
  (hh : Set.MapsTo p (genericPoints X) (genericPoints Y)) (hY : IsRegular Y)
  {D : AlgebraicCycle Y ℚ} (hD : D.IsWeilDivisor)

include hp

open scoped Classical in
/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the pullback of a divisor.

Source statement: "Consider [...] a $\mathbb{Q}$-divisor $B = \sum_i b_iD_i$.  [...]  Moreover,
$p^\ast B = \sum_i b_i(D_i \times_Y Y^\prime)$."

The divisors $D_i$ are the closures of the points of the set `T`.  By
`AlgebraicGeometry.comap_vanishingIdeal_closure_and_pairwiseDisjoint` the prime divisors of $D_i
\times_Y Y^\prime$ are the points of codimension one over the point `t` of `T` which belongs to
$D_i$; there the coefficient of the pullback is $b_i$, and at all other points it is zero.  That `B`
is `ℚ`-Cartier is `AlgebraicGeometry.isRatCartier_of_isRegular`.  Strict normal crossings are not
needed. The scheme $Y^\prime$ is regular, by
`AlgebraicGeometry.Scheme.Hom.IsRegular.isRegular_source`, so that it is normal by AxiomMath's
`AlgebraicGeometry.isNormal_of_isRegular`; and `hh` holds by
`AlgebraicGeometry.Scheme.Hom.IsRegular.mapsTo_genericPoints`. -/
@[paper Lan26m "lem:vanishing-snc-base-change" "(pullback)"]
theorem ratCartierPullback_apply_of_isRegular {T : Set Y} (hDT : D.support ⊆ T) (x : X) :
    ratCartierPullback p hh (isRatCartier_of_isRegular hY hD) x =
      if coheight x = 1 ∧ p x ∈ T then D (p x) else 0 := by
  rw [ratCartierPullback_eq_regularPullback hp, AlgebraicCycle.regularPullback_apply]
  by_cases h : D (p x) = 0
  · simp [h]
  · simp [show coheight (p x) = 1 from hD h, show p x ∈ T from hDT h]

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), rounding.

Source statement: "In particular, $\lceil p^\ast B \rceil = p^\ast\lceil B \rceil$."

Normality of $Y^\prime$ and `hh` hold as in
`AlgebraicGeometry.ratCartierPullback_apply_of_isRegular`. -/
@[paper Lan26m "lem:vanishing-snc-base-change" "(rounding)"]
theorem roundUp_ratCartierPullback_of_isRegular :
    (ratCartierPullback p hh (isRatCartier_of_isRegular hY hD)).roundUp.toRat =
      ratCartierPullback p hh (isRatCartier_of_isRegular hY hD.roundUp.toRat) := by
  rw [ratCartierPullback_eq_regularPullback hp, ratCartierPullback_eq_regularPullback hp,
    AlgebraicCycle.roundUp_regularPullback]
  exact (AlgebraicCycle.regularPullback_mapRange hp _ _ _).symm

end Regular

end AlgebraicGeometry
