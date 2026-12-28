/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Composition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreStalk

/-!
# Discrepancies and flat preimmersions

Let $h \colon Y \to W$ be proper and birational and $p \colon W' \to W$ a flat preimmersion, such as
an open immersion or $\operatorname{Spec}(\mathcal{O}_{W,w}) \to W$.  The discrepancies of the base
change of `h` along `p` are those of `h`.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.exists_forall_apply_eq`: the pullback of a divisor along a
  preimmersion exists.
* `AlgebraicGeometry.discrepancy_of_isPullback`: the discrepancies of the base change.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.

## Tags

discrepancy, flat base change, localization
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W W' Y Y' : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian W'] [IsNormal W']
  [IsNoetherian Y] [IsNormal Y] [IsNoetherian Y'] [IsNormal Y']
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ} {Δ' : AlgebraicCycle W' ℚ}

omit [IsNoetherian W] [IsNormal W] [IsNoetherian W'] [IsNormal W'] in
/-- **The pullback of a divisor along a preimmersion** `p`, which has at `x` the coefficient at
`p x`: it exists, since `p` is injective. -/
theorem AlgebraicCycle.exists_forall_apply_eq {R : Type*} [Zero R] (p : W' ⟶ W) [IsPreimmersion p]
    (D : AlgebraicCycle W R) : ∃ D' : AlgebraicCycle W' R, ∀ x, D' x = D (p x) :=
  ⟨{  toFun x := D (p x)
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' x _ := by
        obtain ⟨U, hU, hfin⟩ := D.supportLocallyFiniteWithinDomain' (p x) trivial
        exact ⟨p ⁻¹' U, p.continuous.continuousAt hU,
          Set.Finite.preimage (f := p) p.isEmbedding.injective.injOn hfin⟩ },
    fun _ ↦ rfl⟩

/-- The pullback of $K_W + \Delta$ along a flat preimmersion `p` is $K_{W'} + \Delta'$, where
$\Delta'$ has at `x` the coefficient of $\Delta$ at `p x`. -/
theorem logCanonicalDivisor_pullback (p : W' ⟶ W) [Flat p] [IsPreimmersion p]
    (hp : IsMaximallyDominating p)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) (h' : ∀ x, Δ' x = Δ (p x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    logCanonicalDivisor hω' (s.pullback p) Δ' = ratCartierPullback p hp hΔ := by
  ext x
  have := isIso_stalkMap_of_flat_of_isPreimmersion p x
  rw [ratCartierPullback_apply_of_isIso_stalkMap, logCanonicalDivisor_apply,
    logCanonicalDivisor_apply, RationalSection.divisor_pullback_apply p hω, h']

/-- If $K_W + \Delta$ is `ℚ`-Cartier, then so is its pullback along a flat preimmersion. -/
theorem isRatCartier_logCanonicalDivisor_pullback (p : W' ⟶ W) [Flat p] [IsPreimmersion p]
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) (h' : ∀ x, Δ' x = Δ (p x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor hω' (s.pullback p) Δ') :=
  logCanonicalDivisor_pullback p (isMaximallyDominating_of_flat p) hω hω' s h' hΔ ▸
    isRatCartier_ratCartierPullback p _ hΔ

/-- **Discrepancies and flat preimmersions.**  Let $h'$ be the base change of the proper birational
morphism `h` along a flat preimmersion $p \colon W' \to W$, and $p'$ the projection to `Y`.  If
$\Delta'$ is the pullback of $\Delta$, then the discrepancy of $(W', \Delta')$ at a point $y'$ is
the one of $(W, \Delta)$ at $p'(y')$. -/
theorem discrepancy_of_isPullback {p : W' ⟶ W} {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W}
    [Flat p] [IsPreimmersion p] [IsProper h] [IsProper h'] (sq : IsPullback p' h' h p)
    (hh : IsBirational h) (hh' : IsBirational h') (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj)
    (h₁ : ∀ x, Δ' x = Δ (p x)) (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (y : Y') :
    discrepancy h' hh' hω' (s.pullback p)
      (isRatCartier_logCanonicalDivisor_pullback p hω hω' s h₁ hΔ) y =
        discrepancy h hh hω s hΔ (p' y) := by
  have : Flat p' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : IsPreimmersion p' := MorphismProperty.of_isPullback sq.flip ‹_›
  have := isIso_stalkMap_of_flat_of_isPreimmersion p' y
  have hp : IsMaximallyDominating p := isMaximallyDominating_of_flat _
  have hq : IsMaximallyDominating p' := isMaximallyDominating_of_flat _
  have hc : IsMaximallyDominating (h' ≫ p) := hh'.isMaximallyDominating.comp hp
  have hd : IsMaximallyDominating (p' ≫ h) := hq.comp hh.isMaximallyDominating
  have e₁ : ratCartierPullback h' hh'.isMaximallyDominating
      (isRatCartier_logCanonicalDivisor_pullback p hω hω' s h₁ hΔ) =
        ratCartierPullback (h' ≫ p) hc hΔ := by
    refine Eq.trans ?_ (ratCartierPullback_comp h' p hh'.isMaximallyDominating hp hc hΔ).symm
    congr 1
    exact logCanonicalDivisor_pullback p hp hω hω' s h₁ hΔ
  have e₂ : ratCartierPullback (h' ≫ p) hc hΔ = ratCartierPullback (p' ≫ h) hd hΔ := by
    congr 1
    exact sq.w.symm
  rw [discrepancy, discrepancy, canonicalDivisor_pullback sq hh hh' hω hω' s, e₁, e₂,
    ratCartierPullback_comp p' h hq hh.isMaximallyDominating hd hΔ,
    ratCartierPullback_apply_of_isIso_stalkMap,
    RationalSection.divisor_pullback_apply p' (isDualizingComplex_properShriek h ω hω)]
  rfl

end AlgebraicGeometry
