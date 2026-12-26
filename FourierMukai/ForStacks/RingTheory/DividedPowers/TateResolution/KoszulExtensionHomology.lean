/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.ExteriorHomology
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.KoszulExtensionTensor
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZeroCore

/-!
# The homology of the Koszul extension of a resolution

Let $B$ be a differential graded algebra over $Q$ with projective homogeneous pieces that resolves
a quotient $S$ of $Q$, and let $f_1, \dots, f_r$ be a regular sequence of $Q$ whose elements vanish
in $S$, with $R = Q/(f)$.  Then $R \otimes_Q B$ and the exterior algebra $\bigwedge S^r$ with zero
differential are connected by quasi-isomorphisms from
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.relationCycle`: the cycle
  $\sum_i a_{ij} x_i - y_j$, where $\partial x_i = s_i$ and $f_j = \sum_i a_{ij} s_i$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.baseChangeRelation`: the cycle
  $\sum_i a_{ij} \otimes x_i$ of $R \otimes_Q B$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `exists_isQuasiIso_baseChange_exteriorAlgebra`: the two quasi-isomorphisms, with the images of the
  cycles.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8.

## Tags

Koszul complex, differential graded algebra, exterior algebra, quasi-isomorphism
-/

@[expose] public section

namespace DividedPowers.TateResolution

open OddVariableExtension
open scoped ExteriorAlgebra TensorProduct

universe u v w

attribute [local instance] isDifferentialGradedAlgebra_exteriorGrade_zero

namespace StrictCommDGAlgebra

variable {Q : Type u} [CommRing Q] {S : Type w} [CommRing S] [Algebra Q S]

/-- An isomorphism of modules induces a quasi-isomorphism of the exterior algebras with zero
differential. -/
theorem isQuasiIso_map_linearEquiv_zero {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (e : M ≃ₗ[S] N) :
    IsQuasiIso (exteriorGrade S M) 0 (exteriorGrade S N) 0
      (ExteriorAlgebra.map e.toLinearMap).toRingHom := by
  have h := isQuasiIso_map_linearEquiv e 0 0 fun _ ↦ rfl
  have hM : Koszul.contraction (0 : Module.Dual S M) = 0 := map_zero CliffordAlgebra.contractLeft
  have hN : Koszul.contraction (0 : Module.Dual S N) = 0 := map_zero CliffordAlgebra.contractLeft
  rwa [hM, hN] at h

/-! ### The homology of $R \otimes_Q B$ -/

section Relations

variable (B : StrictCommDGAlgebra.{u, v} Q) {β : B.carrier →ₐ[Q] S}
  (hβ : IsQuasiIso B.grade B.differential (degreeZeroGrade S S) 0 β.toRingHom)
  {e r : ℕ} (s : Fin e → Q) (f : Fin r → Q) (a : Fin e → Fin r → Q) (x : Fin e → B.carrier)

/-- The cycle $\zeta_j = \sum_i a_{ij} x_i - y_j$ of $B\langle y_1, \dots, y_r\rangle$. -/
noncomputable def relationCycle (j : Fin r) : (B.koszulExtension r f).carrier :=
  B.koszulExtensionInclusion r f (∑ i, a i j • x i) - B.koszulExtensionGenerator r f j

variable {s f a x} (hx : ∀ i, x i ∈ B.grade 1)
  (hdx : ∀ i, B.differential (x i) = algebraMap Q B.carrier (s i))
  (hfa : ∀ j, f j = ∑ i, a i j * s i)

include hx in
/-- The element $\zeta_j$ has degree $1$. -/
theorem relationCycle_mem_grade (j : Fin r) :
    B.relationCycle f a x j ∈ (B.koszulExtension r f).grade 1 :=
  sub_mem (B.koszulExtensionInclusion_mem_grade f
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hx i)))
    (B.koszulExtensionGenerator_mem_grade f j)

include hdx hfa in
/-- The element $\zeta_j$ is a cycle. -/
theorem differential_relationCycle (j : Fin r) :
    (B.koszulExtension r f).differential (B.relationCycle f a x j) = 0 := by
  rw [relationCycle, map_sub, differential_koszulExtensionInclusion,
    differential_koszulExtensionGenerator, map_sum]
  simp only [map_smul, hdx]
  rw [hfa j, map_sum, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, AlgHom.commutes, map_mul, Algebra.smul_def]

/-- The cycle $z_j = \sum_i a_{ij} \otimes x_i$ of $R \otimes_Q B$. -/
def baseChangeRelation (R : Type u) [CommRing R] [Algebra Q R] (a : Fin e → Fin r → Q)
    (x : Fin e → B.carrier) (j : Fin r) : (B.baseChange R).carrier :=
  (1 : R) ⊗ₜ[Q] ∑ i, a i j • x i

include hβ hx hdx hfa in
/-- **The homology of $\bar B = R \otimes_Q B$** ([Avr98, Theorem 6.1.8, proof]).  The algebras
$\bar B$ and $\bigwedge S^r$, with zero differential, are connected by quasi-isomorphisms
$\bar B \leftarrow B\langle y_1, \dots, y_r\rangle \to \bigwedge S^r$ under which the cycle
$z_j$ corresponds to the $j$-th basis vector up to sign. -/
theorem exists_isQuasiIso_baseChange_exteriorAlgebra (hB : ∀ n, Module.Projective Q (B.grade n))
    (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f)) {R : Type u} [CommRing R]
    [Algebra Q R]
    (hR : Function.Surjective (algebraMap Q R))
    (hker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f)) :
    ∃ (θ₁ : (B.koszulExtension r f).carrier →+* (B.baseChange R).carrier)
      (θ₂ : (B.koszulExtension r f).carrier →+* ExteriorAlgebra S (Fin r → S)),
      IsQuasiIso (B.koszulExtension r f).grade (B.koszulExtension r f).differential
        (B.baseChange R).grade (B.baseChange R).differential θ₁ ∧
      IsQuasiIso (B.koszulExtension r f).grade (B.koszulExtension r f).differential
        (exteriorGrade S (Fin r → S)) 0 θ₂ ∧
      (∀ b, θ₁ (B.koszulExtensionInclusion r f b) = (1 : R) ⊗ₜ[Q] b ∧
        θ₂ (B.koszulExtensionInclusion r f b) = algebraMap S _ (β b)) ∧
      ∀ j, θ₁ (B.relationCycle f a x j) = B.baseChangeRelation R a x j ∧
        θ₂ (B.relationCycle f a x j) = ExteriorAlgebra.ι S (-Pi.single j 1) := by
  have hβx (i) : β (x i) = 0 := by
    simpa [degreeZeroGrade_succ] using hβ.map_mem_grade 1 _ (hx i)
  have hs (i) : algebraMap Q S (s i) = 0 := by
    have := hβ.map_differential (x i)
    rw [hdx] at this
    exact (β.commutes (s i)).symm.trans this
  have hfS (j) : algebraMap Q S (f j) = 0 := by simp [hfa, hs]
  obtain ⟨θ₁, h₁, h₁b, h₁y⟩ := B.exists_isQuasiIso_koszulExtension_baseChange f hB hf hR hker
  obtain ⟨θ₂, h₂, h₂b, h₂y⟩ := B.exists_isQuasiIso_koszulExtension_exteriorAlgebra f hβ hfS
  refine ⟨θ₁, θ₂, h₁, h₂, fun b ↦ ⟨h₁b b, h₂b b⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · exact (map_sub θ₁ _ _).trans ((congrArg₂ _ (h₁b _) (h₁y j)).trans (sub_zero _))
  · rw [relationCycle, map_sub, h₂b, h₂y]
    simp [hβx]

end Relations

end StrictCommDGAlgebra

end DividedPowers.TateResolution
