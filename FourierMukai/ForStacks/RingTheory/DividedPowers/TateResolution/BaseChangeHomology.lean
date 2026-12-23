/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinEvenVariables
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.CycleSubring
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.KoszulExtensionHomology

/-!
# The homology of the reduction of a resolution modulo a regular sequence

Let $B$ be a differential graded algebra that is a resolution of $S = Q/(s_1, \dots, s_e)$ by
projective $Q$-modules, let $x_1, \dots, x_e$ in $B_1$ satisfy $\partial x_i = s_i$, and let
$f_1, \dots, f_r$ be a regular sequence of $Q$ with $f_j = \sum_i a_{ij} s_i$ and $R = Q/(f)$.  Then
the homology ring of $\bar B = R \otimes_Q B$ is the exterior algebra over $S$ on the classes $w_j$
of the cycles $z_j = \sum_i a_{ij} \bar x_i$ of degree $1$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `exists_ringHom_cycleSubring_baseChange`: the isomorphism $H(\bar B) \cong \bigwedge S^r$.
* `isRegularCycleSequence_baseChangeRelation`: $w_1, \dots, w_r$ is a regular sequence on
  $H(\bar B)$.
* `isHomologyGeneratedFrom_baseChangeRelation`: $w_1, \dots, w_r$ generate $H(\bar B)$ in positive
  degrees.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8.

## Tags

differential graded algebra, homology, exterior algebra, regular sequence
-/

namespace DividedPowers.TateResolution.StrictCommDGAlgebra

open scoped TensorProduct

universe u v w

attribute [local instance] isDifferentialGradedAlgebra_exteriorGrade_zero

variable {Q : Type u} [CommRing Q] {S : Type w} [CommRing S] [Algebra Q S]
  (B : StrictCommDGAlgebra.{u, v} Q) {β : B.carrier →ₐ[Q] S}
  {e r : ℕ} {s : Fin e → Q} {f : Fin r → Q} {a : Fin e → Fin r → Q} {x : Fin e → B.carrier}
  {R : Type u} [CommRing R] [Algebra Q R]

/-- The element $z_j$ of $R \otimes_Q B$ is $\sum_i \bar a_{ij} (1 \otimes x_i)$. -/
theorem baseChangeRelation_eq_sum (j : Fin r) :
    B.baseChangeRelation R a x j = ∑ i, algebraMap Q R (a i j) • ((1 : R) ⊗ₜ[Q] x i) := by
  rw [baseChangeRelation, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [algebraMap_smul, TensorProduct.tmul_smul]

/-- If the $f_j$ map to $0$ in $R$, then $z_j = \sum_i a_{ij} \bar x_i$ is a cycle of degree $1$ of
$R \otimes_Q B$: its differential is the image of $f_j$. -/
theorem baseChangeRelation_mem_cycles (hx : ∀ i, x i ∈ B.grade 1)
    (hdx : ∀ i, B.differential (x i) = algebraMap Q B.carrier (s i))
    (hfa : ∀ j, f j = ∑ i, a i j * s i) (hfR : ∀ j, algebraMap Q R (f j) = 0) (j : Fin r) :
    B.baseChangeRelation R a x j ∈ (B.baseChange R).cycles 1 := by
  refine mem_cycles_iff.2 ⟨Submodule.tmul_mem_baseChange_of_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hx i)), ?_⟩
  have h : B.differential (∑ i, a i j • x i) = f j • (1 : B.carrier) := by
    rw [map_sum, hfa, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, hdx, Algebra.algebraMap_eq_smul_one, smul_smul]
  refine (LinearMap.baseChange_tmul _ _ _).trans ?_
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← algebraMap_smul R, hfR, zero_smul]
  exact TensorProduct.zero_tmul _ _

variable (hβ : IsQuasiIso B.grade B.differential (degreeZeroGrade S S) 0 β.toRingHom)
  (hx : ∀ i, x i ∈ B.grade 1)
  (hdx : ∀ i, B.differential (x i) = algebraMap Q B.carrier (s i))
  (hfa : ∀ j, f j = ∑ i, a i j * s i) (hB : ∀ n, Module.Projective Q (B.grade n))
  (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f))
  (hR : Function.Surjective (algebraMap Q R))
  (hker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f))

include hβ hx hdx hfa hB hf hR hker

/-- **The homology ring of $\bar B = R \otimes_Q B$** ([Avr98, Theorem 6.1.8, proof]).  It is the
exterior algebra over $S$ on the classes $w_j$ of the cycles $z_j$, so that $H_1(\bar B)$ is free on
$w_1, \dots, w_r$ and $H(\bar B) = \bigwedge H_1(\bar B)$: there is a surjective ring homomorphism
from the ring of cycles of $\bar B$ to $\bigwedge S^r$, preserving the degrees, whose kernel
consists of the boundaries, which sends $z_j$ to the $j$-th basis vector and $1 \otimes b$ to
$\beta(b)$ for $b$ of degree $0$. -/
theorem exists_ringHom_cycleSubring_baseChange :
    ∃ Φ : cycleSubring (B.baseChange R).grade (B.baseChange R).differential →+*
        ExteriorAlgebra S (Fin r → S), Function.Surjective Φ ∧
      (∀ y : cycleSubring (B.baseChange R).grade (B.baseChange R).differential,
        Φ y = 0 ↔ (y : (B.baseChange R).carrier) ∈ LinearMap.range (B.baseChange R).differential) ∧
      (∀ (n : ℕ) (y : cycleSubring (B.baseChange R).grade (B.baseChange R).differential),
        (y : (B.baseChange R).carrier) ∈ (B.baseChange R).grade n →
          Φ y ∈ exteriorGrade S (Fin r → S) n) ∧
      (∀ (y : cycleSubring (B.baseChange R).grade (B.baseChange R).differential) (j : Fin r),
        (y : (B.baseChange R).carrier) = B.baseChangeRelation R a x j →
          Φ y = ExteriorAlgebra.ι S (Pi.single j 1)) ∧
      ∀ (y : cycleSubring (B.baseChange R).grade (B.baseChange R).differential),
        ∀ b ∈ B.grade 0, (y : (B.baseChange R).carrier) = (1 : R) ⊗ₜ[Q] b →
          Φ y = algebraMap S _ (β b) := by
  obtain ⟨θ₁, θ₂, h₁, h₂, hb, hz⟩ := B.exists_isQuasiIso_baseChange_exteriorAlgebra hβ hx hdx hfa
    hB hf hR hker
  have h₃ := isQuasiIso_map_linearEquiv_zero (LinearEquiv.neg S (M := Fin r → S))
  obtain ⟨Φ, hΦ, hΦ0, hΦn, hΦu⟩ := h₁.exists_ringHom_cycleSubring (h₃.comp h₂)
  refine ⟨Φ, hΦ, hΦ0, hΦn, fun y j hy ↦ ?_, fun y b hb0 hy ↦ ?_⟩
  · refine (hΦu y _ (B.differential_relationCycle hdx hfa j) ((hz j).1.trans hy.symm)).trans ?_
    refine (congrArg _ (hz j).2).trans ((ExteriorAlgebra.map_apply_ι _ _).trans ?_)
    exact congrArg _ (neg_neg _)
  · refine (hΦu y (B.koszulExtensionInclusion r f b) ?_ ((hb b).1.trans hy.symm)).trans ?_
    · rw [differential_koszulExtensionInclusion,
        IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := B.grade) hb0, map_zero]
    · exact (congrArg _ (hb b).2).trans (AlgHom.commutes _ _)

/-- **The sequence $w_1, \dots, w_r$ is regular on $H(\bar B)$** ([Avr98, Theorem 6.1.8, proof]),
because $H(\bar B)$ is the exterior algebra on it. -/
theorem isRegularCycleSequence_baseChangeRelation :
    IsRegularCycleSequence (B.baseChange R).grade (B.baseChange R).differential 1
      (B.baseChangeRelation R a x) := by
  obtain ⟨θ₁, θ₂, h₁, h₂, -, hz⟩ := B.exists_isQuasiIso_baseChange_exteriorAlgebra hβ hx hdx hfa
    hB hf hR hker
  have hm := B.relationCycle_mem_grade (f := f) (a := a) hx
  have hd := B.differential_relationCycle hdx hfa
  have h := (h₂.isRegularCycleSequence_iff _ hm hd).2 (by
    simp only [fun j ↦ (hz j).2]
    exact isRegularCycleSequence_ι_of_apply_eq _ (fun i ↦ -LinearMap.proj i) fun i j ↦ by
      simp [Pi.single_apply])
  simpa only [fun j ↦ (hz j).1] using (h₁.isRegularCycleSequence_iff _ hm hd).1 h

/-- The classes $w_1, \dots, w_r$ generate $H(\bar B)$ in positive degrees
([Avr98, Theorem 6.1.8, proof]), because $H(\bar B)$ is the exterior algebra on them. -/
theorem isHomologyGeneratedFrom_baseChangeRelation :
    IsHomologyGeneratedFrom (B.baseChange R).grade (B.baseChange R).differential 1
      (B.baseChangeRelation R a x) := by
  obtain ⟨θ₁, θ₂, h₁, h₂, -, hz⟩ := B.exists_isQuasiIso_baseChange_exteriorAlgebra hβ hx hdx hfa
    hB hf hR hker
  have hm := B.relationCycle_mem_grade (f := f) (a := a) hx
  have hd := B.differential_relationCycle hdx hfa
  have h := (h₂.isHomologyGeneratedFrom_iff _ hm hd).2 (by
    simp only [fun j ↦ (hz j).2]
    refine isHomologyGeneratedFrom_ι_of_span_eq_top _ (top_le_iff.1 fun v _ ↦ ?_)
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun j _ ↦ ?_
    have hj : Pi.single j (v j) = (-v j) • (-Pi.single j 1 : Fin r → S) := by
      rw [neg_smul_neg, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  simpa only [fun j ↦ (hz j).1] using (h₁.isHomologyGeneratedFrom_iff _ hm hd).1 h

end DividedPowers.TateResolution.StrictCommDGAlgebra
