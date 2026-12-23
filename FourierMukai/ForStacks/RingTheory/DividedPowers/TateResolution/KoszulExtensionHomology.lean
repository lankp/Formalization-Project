/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.LinearAlgebra.Pi
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.ExteriorHomology
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.KoszulExtension
import StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZeroCore

/-!
# The homology of the Koszul extension of a resolution

Let $B$ be a differential graded algebra over $Q$ that resolves a quotient $S$ of $Q$, and let
$f_1, \dots, f_r$ be elements of $Q$ that vanish in $S$.  Then
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$ is quasi-isomorphic to the exterior
algebra $\bigwedge S^r$ with zero differential.  If moreover $B$
is flat over $Q$ and $f$ is a regular sequence with $R = Q/(f)$, then $R \otimes_Q B$ is connected
to the same algebra by quasi-isomorphisms.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.relationCycle`: the cycle
  $\sum_i a_{ij} x_i - y_j$, where $\partial x_i = s_i$ and $f_j = \sum_i a_{ij} s_i$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.baseChangeRelation`: the cycle
  $\sum_i a_{ij} \otimes x_i$ of $R \otimes_Q B$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `exists_isQuasiIso_koszulExtension_exteriorAlgebra`: the first statement.
* `exists_isQuasiIso_baseChange_exteriorAlgebra`: the second statement, with the images of the
  cycles.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8.

## Tags

Koszul complex, differential graded algebra, exterior algebra, quasi-isomorphism
-/

namespace DividedPowers.TateResolution

open OddVariableExtension
open scoped ExteriorAlgebra TensorProduct

universe u v w

attribute [local instance] isDifferentialGradedAlgebra_exteriorGrade_zero

namespace StrictCommDGAlgebra

variable {Q : Type u} [CommRing Q] {S : Type w} [CommRing S] [Algebra Q S]

/-- The map $(\bigwedge M)\langle y \mid \partial y = 0\rangle \to \bigwedge(M \times S)$ that sends
$y$ to the generator $(0, 1)$ is a quasi-isomorphism, for the zero differential on the target. -/
theorem isQuasiIso_exteriorOddVariable_hom (M : Type*) [AddCommGroup M] [Module S M] :
    IsQuasiIso (OddVariableExtension.grade (exteriorGrade S M) 1)
      (oddExtensionDifferential (exteriorGrade S M) 0 1 0)
      (exteriorGrade S (M × S)) 0 (ExteriorOddVariable.hom (R := S) (M := M)).toRingHom := by
  refine IsQuasiIso.of_bijective
    ⟨ExteriorOddVariable.hom_injective, ExteriorOddVariable.hom_surjective⟩
    (fun n x ↦ (ExteriorOddVariable.mem_grade_iff n x).symm) fun x ↦ ?_
  have h : oddExtensionDifferential (exteriorGrade S M) 0 1 0 x = 0 := by
    apply (coefficients (exteriorGrade S M) 1).injective
    rw [oddExtensionDifferential_coefficients]
    simp
  rw [h, map_zero, LinearMap.zero_apply]

/-- If $M = 0$, then $S \to \bigwedge M$ is a quasi-isomorphism, for the zero differentials. -/
theorem isQuasiIso_algebraMap_exteriorAlgebra (M : Type*) [AddCommGroup M] [Module S M]
    [Subsingleton M] :
    IsQuasiIso (degreeZeroGrade S S) 0 (exteriorGrade S M) 0
      (algebraMap S (ExteriorAlgebra S M)) := by
  have hinj : Function.Injective (algebraMap S (ExteriorAlgebra S M)) :=
    (ExteriorAlgebra.algebraMap_leftInverse M).injective
  refine IsQuasiIso.of_bijective ⟨hinj, fun x ↦ ?_⟩ (mem_grade_iff_of_injective
    (degreeZeroGrade S S) (exteriorGrade S M) hinj fun n c hc ↦ ?_) fun _ ↦ map_zero _
  · induction x using ExteriorAlgebra.induction with
    | algebraMap c => exact ⟨c, rfl⟩
    | ι m => exact ⟨0, by rw [Subsingleton.elim m 0, map_zero, map_zero]⟩
    | mul x y hx hy =>
      obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hx, hy
      exact ⟨c * d, map_mul _ _ _⟩
    | add x y hx hy =>
      obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hx, hy
      exact ⟨c + d, map_add _ _ _⟩
  · obtain rfl | hn := eq_or_ne n 0
    · exact SetLike.algebraMap_mem_graded (exteriorGrade S M) c
    · rw [eq_zero_of_mem_degreeZeroGrade S S hn hc, map_zero]
      exact zero_mem _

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

/-- **The quasi-isomorphism $\beta \otimes A$** ([Avr98, Theorem 6.1.8, proof]).  Let
$\beta : B \to S$ be a quasi-isomorphism, for a `Q`-algebra `S` in degree `0`, and let
$f_1, \dots, f_r$ be elements of `Q` with image `0` in `S`.  Then there is a quasi-isomorphism
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle \to \bigwedge S^r$ to the exterior algebra
with zero differential which extends $\beta$ and sends $y_j$ to the $j$-th basis vector. -/
theorem exists_isQuasiIso_koszulExtension_exteriorAlgebra (B : StrictCommDGAlgebra.{u, v} Q)
    {β : B.carrier →ₐ[Q] S}
    (hβ : IsQuasiIso B.grade B.differential (degreeZeroGrade S S) 0 β.toRingHom) {r : ℕ}
    (f : Fin r → Q) (hf : ∀ j, algebraMap Q S (f j) = 0) :
    ∃ θ : (B.koszulExtension r f).carrier →+* ExteriorAlgebra S (Fin r → S),
      IsQuasiIso (B.koszulExtension r f).grade (B.koszulExtension r f).differential
        (exteriorGrade S (Fin r → S)) 0 θ ∧
      (∀ b, θ (B.koszulExtensionInclusion r f b) = algebraMap S _ (β b)) ∧
      ∀ j, θ (B.koszulExtensionGenerator r f j) = ExteriorAlgebra.ι S (Pi.single j 1) := by
  induction r with
  | zero =>
    refine ⟨_, (isQuasiIso_algebraMap_exteriorAlgebra (S := S) (Fin 0 → S)).comp hβ, fun _ ↦ rfl,
      fun j ↦ j.elim0⟩
  | succ r ih =>
    obtain ⟨θ, hθ, hθb, hθy⟩ := ih (Fin.init f) fun j ↦ hf j.castSucc
    let q := f (Fin.last r)
    have h₁ := hθ.adjoinOneMap ((B.koszulExtension r (Fin.init f)).algebraMap_mem_grade_zero q)
    have hq : θ (algebraMap Q (B.koszulExtension r (Fin.init f)).carrier q) = 0 := by
      rw [← AlgHom.commutes (B.koszulExtensionInclusion r (Fin.init f)) q, hθb, AlgHom.commutes,
        hf, map_zero]
    replace h₁ := (congrArg (fun t ↦ IsQuasiIso _ _ (OddVariableExtension.grade _ 1)
      (oddExtensionDifferential (exteriorGrade S (Fin r → S)) 0 1 t)
      (adjoinOneMap hθ.map_mem_grade)) hq).mp h₁
    have h₂ := isQuasiIso_exteriorOddVariable_hom (S := S) (Fin r → S)
    have h₃ := isQuasiIso_map_linearEquiv_zero (Fin.snocLinearEquiv S r)
    let E := ExteriorAlgebra.map (Fin.snocLinearEquiv S r).toLinearMap
    have hE (p : (Fin r → S) × S) : E (ExteriorAlgebra.ι S p) =
        ExteriorAlgebra.ι S (Fin.snocLinearEquiv S r p) := ExteriorAlgebra.map_apply_ι _ _
    have h (b) : ExteriorOddVariable.hom (adjoinOneMap hθ.map_mem_grade (inclusion _ 1 b)) =
        ExteriorOddVariable.incl (θ b) := by
      rw [adjoinOneMap_inclusion, ExteriorOddVariable.hom_inclusion]
    refine ⟨_, h₃.comp (h₂.comp h₁), fun b ↦ ?_, Fin.lastCases ?_ fun j ↦ ?_⟩
    · refine (congrArg E (h (B.koszulExtensionInclusion r (Fin.init f) b))).trans ?_
      rw [hθb, AlgHom.commutes, AlgHom.commutes]
    · refine (congrArg _ (B.koszulExtensionGenerator_last f)).trans ?_
      refine (congrArg E ((congrArg _ (adjoinOneMap_generator _)).trans
        ExteriorOddVariable.hom_generator)).trans ((hE (0, 1)).trans ?_)
      rw [Fin.snocLinearEquiv_zero_one]
    · refine (congrArg _ (B.koszulExtensionGenerator_castSucc f j)).trans
        ((congrArg E (h _)).trans ?_)
      rw [hθy, ← Fin.snocLinearEquiv_single_zero, ← hE]
      exact congrArg E (ExteriorAlgebra.map_apply_ι _ _)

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
theorem exists_isQuasiIso_baseChange_exteriorAlgebra [Module.Flat Q B.carrier]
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
  obtain ⟨θ₁, h₁, h₁b, h₁y⟩ := B.exists_isQuasiIso_koszulExtension_baseChange f hf hR hker
  obtain ⟨θ₂, h₂, h₂b, h₂y⟩ := B.exists_isQuasiIso_koszulExtension_exteriorAlgebra hβ f hfS
  refine ⟨θ₁, θ₂, h₁, h₂, fun b ↦ ⟨h₁b b, h₂b b⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · exact (map_sub θ₁ _ _).trans ((congrArg₂ _ (h₁b _) (h₁y j)).trans (sub_zero _))
  · rw [relationCycle, map_sub, h₂b, h₂y]
    simp [hβx]

end Relations

end StrictCommDGAlgebra

end DividedPowers.TateResolution
