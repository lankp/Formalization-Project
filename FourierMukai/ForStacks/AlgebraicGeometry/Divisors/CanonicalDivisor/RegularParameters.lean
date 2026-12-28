/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SpecToStalk
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StacksFrontier.RingTheory.Excellent.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BlowupStep
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Denominator
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
import FourierMukai.ForStacks.RingTheory.RegularLocalRing.Valuation

/-!
# The canonical divisor and the valuations of regular parameters

Let `R` be an excellent regular local ring with regular system of parameters $x_1, \dots, x_n$, let
$h \colon Y \to \operatorname{Spec} R$ be proper and birational with `Y` normal, and `y` a point of
codimension one of `Y` over the closed point, with valuation `v`.  If $K = 0$ on
$\operatorname{Spec} R$, then $K_Y$ has at `y` at least the coefficient $\sum_i v(x_i) - 1$.

The proof is the induction over the tower of blowups of the centres of `y`, which ends by
[Kol13, Lemma 2.22].

## Main results

* `AlgebraicGeometry.sum_sub_one_le_canonicalDivisor_of_isRegularLocalRing`.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10 and Lemma 2.22.

## Tags

canonical divisor, discrepancy, regular local ring, regular system of parameters
-/

public section

open CategoryTheory IsLocalRing Order IsDiscreteValuationRing Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

/-- The closed point of a local ring of dimension `n` has codimension `n`. -/
private theorem coheight_eq_of_eq_closedPoint {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}
    (hd : ringKrullDim R = n) {w : Spec (CommRingCat.of R)} (hw : w = closedPoint R) :
    coheight w = n := by
  have h : ringKrullDim ((Spec.structureSheaf R).presheaf.stalk (closedPoint R)) =
      ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (closedPoint R).asIdeal]
    exact maximalIdeal_height_eq_ringKrullDim
  have h₁ := (ringKrullDim_stalk_eq_coheight w).symm.trans (hw ▸ h.trans hd)
  exact_mod_cast h₁

/-- The case of a ring of dimension at most one: then `h` is an isomorphism over the closed
point. -/
private theorem sum_sub_one_le_of_le_one {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsNormal (Spec (CommRingCat.of R))] {Y : Scheme.{u}} [IsNoetherian Y] [IsNormal Y]
    {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))} {n : ℕ} (hn : n ≤ 1)
    (hd : ringKrullDim R = n) {x : Fin n → R} (hx : Ideal.span (Set.range x) = maximalIdeal R)
    (h : Y ⟶ Spec (CommRingCat.of R)) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hs : s.divisor hω = 0) {y : Y}
    (hy' : h y = closedPoint R)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] {m : Fin n → ℕ}
    (hm : ∀ i, addVal _ (h.specToStalk y (x i)) = m i) :
    ∑ i, (m i : ℤ) - 1 ≤ canonicalDivisor h hh hω s y := by
  have hU : h y ∈ h.isoOpen :=
    mem_isoOpen_of_coheight_le_one h hh
      ((coheight_eq_of_eq_closedPoint hd hy').trans_le (by exact_mod_cast hn))
  rw [canonicalDivisor_apply h hh hω s hU, hs]
  suffices h₀ : ∑ i, (m i : ℤ) ≤ 1 by simpa using h₀
  have := isIso_stalkMap_of_isIso_restrict h h.isoOpen hU
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible (Y.presheaf.stalk y)
  obtain ⟨a, b, hb, hab⟩ := h.exists_specToStalk_mul_eq y ϖ
  obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
  · simp
  have ha : a ∈ Ideal.span {x 0} := by
    rw [show ({x 0} : Set R) = Set.range x from Set.range_unique.symm, hx]
    refine (mem_maximalIdeal a).2 fun ha ↦ hϖ.not_isUnit
      (isUnit_of_mul_isUnit_right (x := h.specToStalk y b) ?_)
    rw [hab]
    exact ha.map (h.specToStalk y).hom
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  have h₁ := congrArg (addVal (Y.presheaf.stalk y)) hab
  rw [addVal_mul, map_mul, addVal_mul, addVal_eq_zero_iff.2 hb, addVal_uniformizer hϖ, zero_add,
    hm] at h₁
  have h₂ : (m 0 : ℕ∞) ≤ 1 := h₁ ▸ le_add_self
  simpa using h₂

/-- A regular local ring of dimension at least two is not the local ring of a prime divisor: the
valuation of a common denominator is not zero. -/
private theorem ne_zero_of_hasDenominator {R V : Type*} [CommRing R] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {φ : R →+* V} [IsLocalHom φ] (hφ : Function.Injective φ) {n N : ℕ}
    (hd : ringKrullDim R = n) (hn : 1 < n) (hN : φ.HasDenominator N) : N ≠ 0 := by
  rintro rfl
  have h₁ := (ringKrullDim_eq_of_ringEquiv
    (RingEquiv.ofBijective φ ⟨hφ, hN.surjective⟩)).symm.trans hd
  rw [ringKrullDim_eq_one] at h₁
  norm_cast at h₁
  lia

/-- The step of the induction, in terms of rings: `S` is the local ring of the blowup of `R` at the
centre, $x_{\sigma(0)}$ the parameter which generates the ideal of the exceptional divisor and $t_i$
the quotients.  The valuation of a common denominator drops, and the regular system of parameters
$x'$ of `S` satisfies $\sum_i v(x_i) \leq \sum_j v(x'_j) + k v(x_{\sigma(0)})$. -/
private theorem exists_regularParameters_of_blowup {R S V V' : Type*} [CommRing R]
    [IsRegularLocalRing R] [CommRing S] [IsRegularLocalRing S] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    {φ : R →+* V} [IsLocalHom φ] {φ' : S →+* V'} (hφ' : Function.Injective φ') {ψ : R →+* S}
    (e : V ≃+* V') (he : φ'.comp ψ = (e : V →+* V').comp φ) {k N : ℕ} {x : Fin (k + 1) → R}
    (hx : Ideal.span (Set.range x) = maximalIdeal R) {m : Fin (k + 1) → ℕ}
    (hm : ∀ i, addVal V (φ (x i)) = m i) (hN : φ.HasDenominator N) (hN0 : N ≠ 0)
    {σ : Equiv.Perm (Fin (k + 1))} {t : Fin k → S}
    (ht : ∀ i, ψ (x (σ i.succ)) = ψ (x (σ 0)) * t i)
    (hdvd : ∀ a ∈ maximalIdeal R, ψ (x (σ 0)) ∣ ψ a) (hmem : ψ (x (σ 0)) ∈ maximalIdeal S)
    (hz : ∀ {r : ℕ} (τ : Fin r → Fin k), Function.Injective τ → ∀ z : Fin (r + 1) → maximalIdeal S,
      (z 0).1 = ψ (x (σ 0)) → (∀ i, (z i.succ).1 = t (τ i)) →
        IsPartOfRegularSystemOfParameters z) :
    ∃ M < N, φ'.HasDenominator M ∧ ∃ (n : ℕ) (x' : Fin n → S) (m' : Fin n → ℕ),
      ringKrullDim S = n ∧ Ideal.span (Set.range x') = maximalIdeal S ∧
        (∀ j, addVal V' (φ' (x' j)) = m' j) ∧ ∑ i, m i ≤ ∑ j, m' j + k * m (σ 0) := by
  have : IsLocalHom (φ'.comp ψ) := by
    rw [he]
    infer_instance
  have hv (a : R) : addVal V' (φ' (ψ a)) = addVal V (φ a) :=
    (congrArg _ (RingHom.congr_fun he a)).trans (e.addVal_apply _)
  have h0 (i) : φ' (ψ (x i)) ≠ 0 := fun h0 ↦ by simpa [h0, hm] using hv (x i)
  obtain ⟨M, hM, hM'⟩ := RingHom.HasDenominator.exists_lt (he ▸ hN.ringEquiv_comp e) hN0
    (hx ▸ Ideal.subset_span ⟨σ 0, rfl⟩) (h0 _) hdvd
  have ht0 (i) : φ' (t i) ≠ 0 := fun h' ↦ h0 (σ i.succ) (by rw [ht, map_mul, h', mul_zero])
  choose b hb using fun i ↦ ENat.ne_top_iff_exists.1 (mt addVal_eq_top_iff.1 (ht0 i))
  have hmb (i) : m (σ i.succ) = m (σ 0) + b i := by
    have h' := hv (x (σ i.succ))
    rw [ht, map_mul, addVal_mul, hv, hm, hm, ← hb] at h'
    exact_mod_cast h'.symm
  obtain ⟨n, x', m', hd', hx', hm', hle⟩ := exists_addVal_add_sum_le_sum hφ' hmem hz
    ((hv _).trans (hm _)) fun i ↦ (hb i).symm
  refine ⟨M, hM, hM', n, x', m', hd', hx', hm', ?_⟩
  rw [← Equiv.sum_comp σ, Fin.sum_univ_succ]
  simp only [hmb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  lia

/-- The induction on the valuation `N` of a common denominator. -/
private theorem sum_sub_one_le_of_hasDenominator (N : ℕ) : ∀ {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsNormal (Spec (CommRingCat.of R))] {Y : Scheme.{u}} [IsNoetherian Y]
    [IsNormal Y] {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))} {n : ℕ}
    (_ : IsExcellent R) (_ : ringKrullDim R = n) {x : Fin n → R}
    (_ : Ideal.span (Set.range x) = maximalIdeal R) (h : Y ⟶ Spec (CommRingCat.of R)) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (_ : s.divisor hω = 0) {y : Y} (_ : coheight y = 1) (_ : h y = closedPoint R)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] {m : Fin n → ℕ}
    (_ : ∀ i, addVal _ (h.specToStalk y (x i)) = m i)
    (_ : (h.specToStalk y).hom.HasDenominator N),
    ∑ i, (m i : ℤ) - 1 ≤ canonicalDivisor h hh hω s y := by
  induction N using Nat.strong_induction_on with | _ N ih
  intro R _ _ _ Y _ _ ω n hR hd x hx h _ hh hω s hs y hy hy' _ m hm hN
  obtain hn | hn := le_or_gt n 1
  · exact sum_sub_one_le_of_le_one hn hd hx h hh hω s hs hy' hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn.le
  have := IsRegularLocalRing.isDomain R
  have hloc := h.isLocalHom_specToStalk hy'
  obtain ⟨S, _, _, _, Y₁, _, _, h₁, _, hh₁, ω₁, hω₁, s₁, y₁, ψ, e, σ, t, hS, hs₁, hy₁', hy₁, he, ht,
    hdvd, hmem, hz, hK⟩ := exists_canonicalDivisor_eq_add_blowup hR (by lia : 0 < k)
      (by exact_mod_cast hd) hx h hh hω s hs hy hy' hm
  have : IsDiscreteValuationRing (Y₁.presheaf.stalk y₁) :=
    isDiscreteValuationRing_stalk_of_coheight_eq_one hy₁'
  have := IsRegularLocalRing.isDomain S
  obtain ⟨M, hM, hM', n', x', m', hd', hx', hm', hle⟩ := exists_regularParameters_of_blowup
    (hh₁.injective_specToStalk y₁) e (RingHom.ext he) hx hm hN
    (ne_zero_of_hasDenominator (hh.injective_specToStalk y) hd hn hN) ht hdvd hmem hz
  have hK₁ := ih M hM hS hd' hx' h₁ hh₁ hω₁ s₁ hs₁ hy₁' hy₁ hm' hM'
  have hle' : ∑ i, (m i : ℤ) ≤ ∑ j, (m' j : ℤ) + k * m (σ 0) := by exact_mod_cast hle
  rw [hK]
  linarith

/-- **The inequality behind [Kol13, 2.10].**  Let `R` be an excellent regular local ring with
regular system of parameters $x_1, \dots, x_n$, and `s` a rational section of a dualizing complex
with divisor $0$.  Let $h \colon Y \to \operatorname{Spec} R$ be proper and birational, `Y` normal
Noetherian, and `y` a point of codimension one over the closed point, with valuation `v`.  Then the
canonical divisor of `Y` defined by `s` has at `y` at least the coefficient $\sum_i v(x_i) - 1$.

As in [Kol13, 2.10] the centre of `y` is blown up repeatedly, which ends by [Kol13, Lemma 2.22]: at
each step $K = b^*K + (\operatorname{codim} - 1)E$. -/
theorem sum_sub_one_le_canonicalDivisor_of_isRegularLocalRing {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsNormal (Spec (CommRingCat.of R))] (hR : IsExcellent R)
    {Y : Scheme.{u}} [IsNoetherian Y] [IsNormal Y]
    {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))} {n : ℕ} (hd : ringKrullDim R = n)
    {x : Fin n → R} (hx : Ideal.span (Set.range x) = maximalIdeal R)
    (h : Y ⟶ Spec (CommRingCat.of R)) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hs : s.divisor hω = 0) {y : Y}
    (hy : coheight y = 1) (hy' : h y = closedPoint R)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] {m : Fin n → ℕ}
    (hm : ∀ i, addVal _ (h.specToStalk y (x i)) = m i) :
    ∑ i, (m i : ℤ) - 1 ≤ canonicalDivisor h hh hω s y :=
  let ⟨N, hN⟩ := hh.exists_hasDenominator (y := y)
  sum_sub_one_le_of_hasDenominator N hR hd hx h hh hω s hs hy hy' hm hN

end AlgebraicGeometry
