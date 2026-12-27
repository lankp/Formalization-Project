/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
public import FourierMukai.Tags.Attribute
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.RegularBaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Existence
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Basic

/-!
# The pullback of a pair along a regular morphism

Let `p` be a regular morphism of normal Noetherian schemes $W' \to W$ and $\omega$ a dualizing
complex on `W` whose pullback is a dualizing complex on $W'$.  Then
$K_{W'} + p^*\Delta = p^*(K_W + \Delta)$ for the canonical divisors defined by $\omega$ and a
rational section and by their pullbacks.  In particular, the pullback of a pair is a pair.

## Main results

* `AlgebraicGeometry.logCanonicalDivisor_regularPullback`
* `AlgebraicGeometry.IsPair.regularPullback`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.32.

## Tags

pair, canonical divisor, regular morphism
-/

public section

open CategoryTheory
open Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W W' : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian W'] [IsNormal W']
  {p : W' ⟶ W} {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- The pullback of a `ℚ`-Cartier divisor along a regular morphism is `ℚ`-Cartier. -/
theorem IsRatCartier.regularPullback (hp : p.IsRegular) (hΔ : IsRatCartier Δ) :
    IsRatCartier (Δ.regularPullback hp) :=
  ratCartierPullback_eq_regularPullback hp ⟨hp.mapsTo_genericPoints⟩ hΔ ▸
    isRatCartier_ratCartierPullback p _ hΔ

/-- **Lemma 9.32** (`lem:vanishing-klt-base-change`), the canonical divisor.

Source statement: "Let $W$ be a normal excellent Noetherian scheme over $\mathbb{Q}$ with a
dualizing complex $\omega^\bullet_W$ and $(W,\Delta)$ a klt pair.  Consider a regular morphism
$p\colon W^\prime \to W$ with $W^\prime$ Noetherian and excellent.  Suppose that
$\mathbf{L}p^\ast\omega^\bullet_W$ is a dualizing complex on $W^\prime$.  [...]  The canonical
divisor $K_{W^\prime}$ associated with $\mathbf{L}p^\ast\omega^\bullet_W$ and the pullback of the
rational sections defining $K_W$ satisfies
$K_{W^\prime} + p^\ast\Delta = p^\ast(K_W + \Delta)$."

It holds for every `ℚ`-divisor $\Delta$.  If $K_W + \Delta$ is `ℚ`-Cartier, then the right-hand side
is its pullback as a `ℚ`-Cartier divisor, by
`AlgebraicGeometry.ratCartierPullback_eq_regularPullback`.  That $W'$ is normal is no further
assumption, by `AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source`.  The last claim of the
lemma, that $(W', p^*\Delta)$ is klt, is not stated here; `AlgebraicGeometry.IsPair.regularPullback`
says that it is a pair. -/
@[paper Lan26m "lem:vanishing-klt-base-change" "(canonical divisor)"]
theorem logCanonicalDivisor_regularPullback [Flat p] (hp : p.IsRegular)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) (Δ : AlgebraicCycle W ℚ) :
    logCanonicalDivisor hω' (s.pullback p) (Δ.regularPullback hp) =
      (logCanonicalDivisor hω s Δ).regularPullback hp := by
  classical
  ext x
  rw [logCanonicalDivisor_apply, s.divisor_pullback hp hω hω']
  simp only [AlgebraicCycle.regularPullback_apply, logCanonicalDivisor_apply]
  split_ifs <;> simp

/-- The pullback $(W', p^*\Delta)$ of a pair $(W,\Delta)$ along a regular morphism `p` is a pair, if
the pullback of some dualizing complex on `W` is a dualizing complex on $W'$. -/
theorem IsPair.regularPullback (hΔ : IsPair Δ) (hp : p.IsRegular) (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) : IsPair (Δ.regularPullback hp) := by
  classical
  have := hp.flat
  obtain ⟨s⟩ := RationalSection.nonempty hω
  refine (isPair_iff hω' (s.pullback p)).2 ⟨AlgebraicCycle.isWeilDivisor_regularPullback hp Δ,
    fun x ↦ ?_, ?_⟩
  · rw [AlgebraicCycle.regularPullback_apply]
    split_ifs
    exacts [hΔ.nonneg _, le_rfl]
  · rw [logCanonicalDivisor_regularPullback hp hω hω']
    exact ((isPair_iff hω s).1 hΔ).2.2.regularPullback hp

end AlgebraicGeometry
