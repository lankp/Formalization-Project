/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TorIndependentDivisor
public import SchemeTheory.Varieties.ExpectedCodimension

/-!
# Two divisors in a hypersurface

Let $H$ be a hypersurface in a Cohen–Macaulay scheme $P$ over a field, and let $D_1, D_2$ be
effective Cartier divisors of $H$ with intersection $W$. If $W$ has codimension three in $P$, then
$D_1$ and $D_2$ are Tor-independent over $H$.

## Main results

* `AlgebraicGeometry.torIndependent_of_topologicalKrullDim`
-/

public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- The dimension of a Noetherian local ring is finite. -/
private theorem ringKrullDim_lt_of_add_one_le {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {b : WithBot ℕ∞} (h : ringKrullDim R + 1 ≤ b) : ringKrullDim R < b := by
  refine lt_of_lt_of_le ?_ h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim R = n := by
    have h₁ : ringKrullDim R ≠ ⊤ := ringKrullDim_lt_top.ne
    have h₂ : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h₂
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp (fun h ↦ h₁ (by rw [← ha, h]; rfl) : a ≠ ⊤)
    exact ⟨n, ha.symm⟩
  rw [hn]
  exact_mod_cast Nat.lt_succ_self n

variable {k : Type u} [Field k] {P H D W D' : Scheme.{u}}
  [IsLocallyNoetherian D'] [IsLocallyNoetherian W]
  [IrreducibleSpace P] (f : P ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  {ι : H ⟶ P} [IsClosedImmersion ι] {j : D ⟶ H} [IsClosedImmersion j]

include f in
/-- Two effective Cartier divisors of a hypersurface are Tor-independent, if their intersection has
codimension three in the ambient scheme. -/
theorem torIndependent_of_topologicalKrullDim (hP : IsCohenMacaulay P)
    (hι : IsEffectiveCartierDivisor ι.ker) (h₁ : IsEffectiveCartierDivisor j.ker)
    {j' : D' ⟶ H} [IsClosedImmersion j'] (h₂ : IsEffectiveCartierDivisor j'.ker)
    {p : W ⟶ D} {q : W ⟶ D'} (sq : IsPullback p q j j')
    (hW : topologicalKrullDim W + 3 ≤ topologicalKrullDim P) : TorIndependent j j' := by
  have : IsClosedImmersion q := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨hH, d⟩ := isCohenMacaulay_and_ringKrullDim_stalk_of_isEffectiveCartierDivisor ι hP hι
  obtain ⟨hC, d'⟩ := isCohenMacaulay_and_ringKrullDim_stalk_of_isEffectiveCartierDivisor j' hH h₂
  refine torIndependent_of_isEffectiveCartierDivisor sq h₁
    (isEffectiveCartierDivisor_of_ringKrullDim_stalk_lt q hC ?_ fun x ↦
      ringKrullDim_lt_of_add_one_le (ENat.WithBot.add_le_add_one_right_iff.1
        (ENat.WithBot.add_le_add_one_right_iff.1 ?_)))
  · have hk : q.ker = j.ker.comap j' := by
      rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j j',
        ← sq.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    rw [hk]
    refine isLocallyPrincipal_of_stalk_isPrincipal _ fun x _ ↦ ?_
    obtain ⟨t, -, ht⟩ := exists_isRegular_stalk_eq_span h₁ (j' x)
    exact ⟨_, by rw [stalk_comap, ht, Ideal.map_span, Set.image_singleton]⟩
  · rw [d', d, add_assoc, add_assoc]
    exact ringKrullDim_stalk_add_le_of_isClosedImmersion f (q ≫ j' ≫ ι) (c := 3) hW x

end AlgebraicGeometry
