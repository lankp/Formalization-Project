/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LogResolution.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
import StacksFrontier.Topology.Dimension.MaximalPointDrop

/-!
# The crepant divisor of a log resolution

Let $h \colon Y \to W$ be a log resolution of $(W, \Delta)$.  The divisor `B` with
$K_Y + B = h^*(K_W + \Delta)$ has strict normal crossings support, since its support is contained in
the union of the exceptional locus and the strict transform of the support of $\Delta$.

## Main results

* `AlgebraicGeometry.IsLogResolution.hasStrictNormalCrossingsSupport_crepantDivisor`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (3).

## Tags

log resolution, strict normal crossings, discrepancy, crepant
-/

public section

open CategoryTheory Order TopologicalSpace
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

omit [IsNoetherian W] [IsNormal W] [IsNormal Y] in
/-- The exceptional locus of a log resolution together with the strict transform of the divisor is
the union of prime divisors. -/
private theorem IsLogResolution.coe_exceptionalLocus_sup {h : Y ⟶ W} (hh : IsLogResolution h Δ)
    (hw : Δ.IsWeilDivisor) :
    ((h.exceptionalLocus ⊔ (strictTransformCycle h Δ).closedSupport : Closeds Y) : Set Y) =
      ⋃ t ∈ {t | coheight t = 1 ∧ (t ∈ h.exceptionalLocus ∨ strictTransformCycle h Δ t ≠ 0)},
        closure {t} := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun t ⟨_, ht⟩ ↦ ?_)
  · rintro y (hy | hy)
    · obtain ⟨z, hz, hzy, hmax⟩ := exists_specializes_forall_specializes_imp_eq
        h.exceptionalLocus.isClosed hy
      exact Set.mem_iUnion₂.2 ⟨z, ⟨hh.coheight_eq_one z hz hmax, .inl hz⟩,
        specializes_iff_mem_closure.1 hzy⟩
    · rw [SetLike.mem_coe, ← SetLike.mem_coe, AlgebraicCycle.coe_closedSupport] at hy
      obtain ⟨t, ht, hty⟩ := Set.mem_iUnion₂.1 hy
      exact Set.mem_iUnion₂.2 ⟨t, ⟨isWeilDivisor_strictTransformCycle h Δ hw ht, .inr ht⟩, hty⟩
  · refine (Closeds.isClosed _).closure_subset_iff.2 (Set.singleton_subset_iff.2 ?_)
    exact ht.imp id fun h' ↦ subset_closure h'

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), a step of the proof: the divisor `B` of a
log resolution of $(W, \Delta)$ has strict normal crossings support.

Source statement: "By [Lemma 9.6], the support of $B = -\sum_F a(F, W,\Delta)F$ is contained in
$\operatorname{Exc}(h) \cup h^{-1}_\ast(\operatorname{Supp}(\Delta))$.  Hence, $B$ has strict normal
crossings support (see [Remark 9.5 (2)])." -/
theorem IsLogResolution.hasStrictNormalCrossingsSupport_crepantDivisor {h : Y ⟶ W} [IsProper h]
    (hh : IsLogResolution h Δ) (hw : Δ.IsWeilDivisor) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    HasStrictNormalCrossingsSupport
      (crepantDivisor h hh.isBirational hω s hΔ).closedSupport := by
  refine hh.hasStrictNormalCrossingsSupport.mono hh.isRegular (fun t ht ↦ ht.1)
    (hh.coe_exceptionalLocus_sup hw)
    (fun t ht ↦ isWeilDivisor_crepantDivisor h hh.isBirational hω s hΔ ht)
    (AlgebraicCycle.coe_closedSupport _) ?_
  refine (Closeds.isClosed _).closure_subset_iff.2 fun y hy ↦ ?_
  by_cases hU : h y ∈ h.isoOpen
  · refine .inr (subset_closure ?_)
    rw [Function.mem_support] at hy ⊢
    rwa [strictTransformCycle_apply_of_mem h Δ hU, ← neg_neg (Δ (h y)),
      ← discrepancy_of_mem_isoOpen h hh.isBirational hω s hΔ hU, ← crepantDivisor_apply]
  · exact .inl hU

end AlgebraicGeometry
