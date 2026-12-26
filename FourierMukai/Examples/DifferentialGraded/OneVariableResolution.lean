/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDerivationSelf
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaIndecomposablesHom
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.MixedDegreeConstruction
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.PolynomialDifferential

/-!
# Example: the resolution `P⟨x⟩` of `P/(t)` and its Γ-derivations

Let `P` be a commutative ring and `t ∈ P`.  The graded divided power polynomial algebra $P\langle
x\rangle$ on one variable of degree one with $\partial x=t$ is the Koszul complex of `t`. For a
non-zero-divisor `t` it is a resolution of $S=P/(t)$, and for a non-unit `t` there is a nonzero
chain Γ-derivation $x\mapsto1$ of degree $-1$ into `S`.  This is a witness for the hypotheses of
[Avr98, Proposition 6.2.3 to Proposition 6.2.7].

## Main results

* `DividedPowers.TateResolution.exists_oneVariable_differential`: the algebra
  $P\langle x\rangle$ with $\partial x=t$ exists.
* `…GradedDividedPowerPolynomial.exists_d_eq_of_oneVariable`: it is acyclic in positive degrees
  when `t` is a non-zero-divisor.
* `…GradedDividedPowerPolynomial.boundaryIdeal_of_oneVariable`: the ideal `J` is `(t)`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §6.2.

## Tags

divided powers, derivation, Tate resolution, Koszul complex
-/

public section

universe u

open CategoryTheory DifferentialGradedModule

namespace DividedPowers.TateResolution

namespace GradedDividedPowerPolynomial

variable {R P A : Type u} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  {j : G.Variable} (hj : ∀ i, i = j) (hdeg : G.varDegree j = 1)

include hj hdeg

/-- Every element of $P\langle x\rangle$, for a single variable `x` of degree one, is $p+qx$ with
`p`, `q` in `P`. -/
theorem exists_eq_add_mul_generator (a : A) : ∃ p q : P, a = ι p + ι q * G.generator j := by
  classical
  obtain ⟨S, hS⟩ := G.finite_support a
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · obtain ⟨p, rfl⟩ := exists_coefficient_of_mem_stage_empty G (fun k ↦ Finset.notMem_empty k) hS
    exact ⟨p, 0, by rw [map_zero, zero_mul, add_zero]⟩
  obtain ⟨b₀, b₁, h₀, h₁, rfl⟩ := (stage_insert_odd_decomposition G ∅ S j
    (Finset.notMem_empty j) (fun k ↦ ⟨fun _ ↦ Or.inl (hj k), fun _ ↦ hj k ▸ hj i ▸ hi⟩)
    (show Odd (G.varDegree j) from hdeg ▸ odd_one)).1 a hS
  obtain ⟨p, rfl⟩ := exists_coefficient_of_mem_stage_empty G (fun k ↦ Finset.notMem_empty k) h₀
  obtain ⟨q, rfl⟩ := exists_coefficient_of_mem_stage_empty G (fun k ↦ Finset.notMem_empty k) h₁
  exact ⟨p, q, rfl⟩

variable {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d] {t : P}
  (hd : d (G.generator j) = ι t)

omit hj hdeg in
include hd in
/-- The differential of $P\langle x\rangle$ with $\partial x=t$ is $p+qx\mapsto qt$. -/
theorem d_add_mul_generator (p q : P) : d (ι p + ι q * G.generator j) = ι (q * t) := by
  rw [map_add, IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (G.coefficient_mem p),
    IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (G.coefficient_mem q) (G.generator_mem_grade j),
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (G.coefficient_mem q), hd, map_mul]
  simp

include hd

/-- The algebra $P\langle x\rangle$ with $\partial x=t$ is acyclic in positive degrees when `t` is a
non-zero-divisor. -/
theorem exists_d_eq_of_oneVariable (ht : t ∈ nonZeroDivisors P) (m : ℕ) (a : A) (hm : 0 < m)
    (ha : a ∈ 𝒜 m) (hda : d a = 0) : ∃ b ∈ 𝒜 (m + 1), d b = a := by
  obtain ⟨p, q, rfl⟩ := G.exists_eq_add_mul_generator hj hdeg a
  rw [G.d_add_mul_generator hd] at hda
  obtain rfl : q = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff ht).1
    (G.coefficient_injective (hda.trans (map_zero ι).symm))
  rw [map_zero, zero_mul, add_zero] at ha ⊢
  have h0 := DirectSum.decompose_of_mem_ne 𝒜 ha hm.ne'
  rw [DirectSum.decompose_of_mem_same 𝒜 (G.coefficient_mem p)] at h0
  exact ⟨0, zero_mem _, by rw [map_zero, h0]⟩

/-- For $P\langle x\rangle$ with $\partial x=t$ the ideal `J`, the kernel of
$P\to H_0(P\langle x\rangle)$, is `(t)`. -/
theorem boundaryIdeal_of_oneVariable : G.boundaryIdeal d = Ideal.span {t} := by
  ext p
  rw [mem_boundaryIdeal, Ideal.mem_span_singleton']
  refine ⟨fun ⟨b, _, hb⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨ι q * G.generator j, ?_, ?_⟩⟩
  · obtain ⟨p', q, rfl⟩ := G.exists_eq_add_mul_generator hj hdeg b
    exact ⟨q, G.coefficient_injective ((G.d_add_mul_generator hd p' q).symm.trans hb)⟩
  · have h := SetLike.mul_mem_graded (G.coefficient_mem q) (G.generator_mem_grade j)
    rwa [hdeg] at h
  · have h := G.d_add_mul_generator hd 0 q
    rwa [map_zero, zero_add, hq] at h

end GradedDividedPowerPolynomial

/-- Over every commutative ring `P` there is a graded divided power polynomial algebra
$P\langle x\rangle$ on exactly one variable, of degree one. -/
private theorem exists_gradedDividedPowerPolynomial_oneVariable (P : Type u) [CommRing P] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra P A) (𝒜 : ℕ → Submodule P A) (_ : GradedAlgebra 𝒜)
      (_ : IsStrictlyGradedComm 𝒜) (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[P] A)
      (G : GradedDividedPowerPolynomial 𝒜 γ ι) (j : G.Variable),
      (∀ i, i = j) ∧ G.varDegree j = 1 := by
  obtain ⟨A, ringA, algebraA, 𝒜, gradedA, strictA, γ, ι, h, hidx⟩ :=
    exists_gradedDividedPowerPolynomial.{u, u, u} (R := P) P
      fun n ↦ {_x : PUnit.{u + 1} // n = 0}
  let G : GradedDividedPowerPolynomial 𝒜 γ ι :=
    { indices := h.indices
      generator := h.generator
      generator_mem := h.generator_mem
      coefficient_mem := h.coefficient_mem
      coefficient_injective := h.coefficient_injective
      finite_support := h.finite_support
      successor := fun S j hj ↦
        letI : DecidableEq (Σ n : ℕ, h.indices n) := Classical.decEq _
        h.successor S (insert j S) j hj fun _ ↦ Finset.mem_insert }
  have hzero (i : G.Variable) : i.1 = 0 := ((congrFun hidx i.1).mp i.2).2
  let j : G.Variable := ⟨0, (congrFun hidx 0).mpr ⟨PUnit.unit, rfl⟩⟩
  have hj (i : G.Variable) : i = j := by
    obtain ⟨n, i⟩ := i
    obtain rfl : n = 0 := hzero ⟨n, i⟩
    have hs : Subsingleton (h.indices 0) := by
      rw [hidx]
      infer_instance
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  exact ⟨A, ringA, algebraA, 𝒜, gradedA, strictA, γ, ι, G, j, hj, rfl⟩

/-- For every commutative ring `P` and `t ∈ P` there is a graded divided power polynomial algebra
$P\langle x\rangle$ on one variable of degree one, with a differential compatible with the divided
powers and $\partial x=t$. -/
theorem exists_oneVariable_differential (P : Type u) [CommRing P] (t : P) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra P A) (𝒜 : ℕ → Submodule P A) (_ : GradedAlgebra 𝒜)
      (_ : IsStrictlyGradedComm 𝒜) (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[P] A)
      (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[P] A)
      (_ : IsDifferentialGradedAlgebra 𝒜 d) (_ : IsCompatibleWithDifferential γ d)
      (j : G.Variable), (∀ i, i = j) ∧ G.varDegree j = 1 ∧ d (G.generator j) = ι t := by
  obtain ⟨A, ringA, algebraA, 𝒜, gradedA, strictA, γ, ι, G, j, hj, hdeg⟩ :=
    exists_gradedDividedPowerPolynomial_oneVariable P
  obtain ⟨d, hdι, hdj, hd0, hdm, hdl, hdd⟩ :=
    exists_differential_gradedDividedPowerPolynomial 𝒜 γ ι G (fun _ ↦ ι t) fun i ↦ by
      rw [hj i, Nat.succ.inj hdeg]
      exact G.coefficient_mem t
  refine ⟨A, ringA, algebraA, 𝒜, gradedA, strictA, γ, ι, G, d,
    ⟨hd0 _, hdm _ _, fun a ↦ ?_, hdl _ _ _ _⟩, ⟨hdd _ _⟩, j, hj, hdeg, hdj j⟩
  obtain ⟨p, q, rfl⟩ := G.exists_eq_add_mul_generator hj hdeg a
  rw [map_add, hdι, hdl 0 1 _ _ (G.coefficient_mem q)
    (hdeg ▸ G.generator_mem_grade j), hdι, hdj j]
  simp [← map_mul, hdι]

/-- **A witness for the hypotheses of [Avr98, Proposition 6.2.3 to Proposition 6.2.7].**  Let `t` be
a non-zero-divisor and not a unit in `P`, and $P\langle x\rangle$ the algebra on one variable of
degree one with $\partial x=t$.  The augmentation $\beta\colon P\langle x\rangle\to S=P/(t)$ is a
surjective quasi-isomorphism and not an isomorphism.  There is a chain Γ-derivation
$\kappa\colon P\langle x\rangle\to S$ of degree $-1$ with $\kappa(x)=1\neq0$; it is $\xi\pi$ for a
chain map `ξ` on the complex of Γ-indecomposables, and $\beta\vartheta$ for a chain Γ-derivation
$\vartheta\colon P\langle x\rangle\to P\langle x\rangle$ with $\vartheta(x)=1$. -/
example (P : Type u) [CommRing P] (t : P) (ht : t ∈ nonZeroDivisors P) (hu : ¬IsUnit t) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra P A) (𝒜 : ℕ → Submodule P A) (_ : GradedAlgebra 𝒜)
      (_ : IsStrictlyGradedComm 𝒜) (γ : DividedPowerStructure 𝒜) (ι : P →ₐ[P] A)
      (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[P] A)
      (_ : IsDifferentialGradedAlgebra 𝒜 d) (_ : IsCompatibleWithDifferential γ d)
      (j : G.Variable),
      Function.Surjective (zerothHomologyAugmentation 𝒜 d).toFun ∧
      QuasiIso ((forgetToCochainComplex _).map (zerothHomologyAugmentation 𝒜 d)) ∧
      ¬Function.Injective (zerothHomologyAugmentation 𝒜 d).toFun ∧
      ∃ κ : A →ₗ[P] (zerothHomologyModule 𝒜 d).M,
        G.IsGammaDerivation (zerothHomologyModule 𝒜 d).grading (-1) κ ∧
        gammaDerivationDifferential d (zerothHomologyModule 𝒜 d) 1 κ = 0 ∧
        κ (G.generator j) ≠ 0 ∧
        (∃ ξ : HomogeneousMap _ (G.gammaIndecomposables d) (zerothHomologyModule 𝒜 d) 1,
          homogeneousMapDifferential _ ξ = 0 ∧ ξ.1 ∘ₗ G.gammaIndecomposablesMk d = κ) ∧
        ∃ ϑ : A →ₗ[P] A, G.IsGammaDerivation (cohomologicalGrade 𝒜) (-1) ϑ ∧
          d ∘ₗ ϑ = DifferentialGraded.gradedSign P 1 • (ϑ ∘ₗ d) ∧ ϑ (G.generator j) = 1 ∧
          (zerothHomologyAugmentation 𝒜 d).toFun ∘ₗ ϑ = κ := by
  obtain ⟨A, _, _, 𝒜, _, _, γ, ι, G, d, _, _, j, hj, hdeg, hd⟩ :=
    exists_oneVariable_differential P t
  have hexact := G.exists_d_eq_of_oneVariable hj hdeg hd ht
  have h1 : zerothHomologyMk 𝒜 d 1 ≠ 0 := by
    rw [← map_one ι, Ne, G.zerothHomologyMk_coefficient_eq_zero_iff d,
      G.boundaryIdeal_of_oneVariable hj hdeg hd, Ideal.mem_span_singleton]
    exact fun h ↦ hu (isUnit_of_dvd_one h)
  obtain ⟨ξ, hξ, hξ1, -⟩ :=
    G.exists_homogeneousMap_gammaIndecomposables_zerothHomologyModule d 1 (fun _ ↦ 1)
      fun i hi ↦ absurd hi (by rw [hj i, hdeg]; decide)
  have hξj : ξ.1 (G.gammaIndecomposablesMk d (G.generator j)) = zerothHomologyMk 𝒜 d 1 :=
    (hξ1 j hdeg).trans (by rw [map_one])
  obtain ⟨ϑ, hϑ, hϑc, hβϑ, hϑj⟩ :=
    G.exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk_of_generator d
      (U := regularModule (regradedDifferentialGradedAlgebra 𝒜 d))
      (fun k hk ↦ cohomologicalGrade_of_pos 𝒜 hk) (zerothHomologyAugmentation 𝒜 d)
      (zerothHomologyAugmentation_surjective 𝒜 d) (quasiIso_zerothHomologyAugmentation hexact) hξ
      (fun _ ↦ (1 : A)) (fun _ _ ↦ SetLike.one_mem_graded (cohomologicalGrade 𝒜))
      fun i _ ↦ by rw [hj i, hξj]; rfl
  refine ⟨A, _, _, 𝒜, _, _, γ, ι, G, d, _, _, j, zerothHomologyAugmentation_surjective 𝒜 d,
    quasiIso_zerothHomologyAugmentation hexact, fun hinj ↦ h1 ?_,
    ξ.1 ∘ₗ G.gammaIndecomposablesMk d, G.isGammaDerivation_comp_gammaIndecomposablesMk d ξ,
    G.gammaDerivationDifferential_comp_gammaIndecomposablesMk_eq_zero d hξ, fun h ↦ h1 ?_,
    ⟨ξ, hξ, rfl⟩, ϑ, hϑ, sub_eq_zero.1 hϑc, hϑj j hdeg, hβϑ⟩
  · have hx : zerothHomologyMk 𝒜 d (G.generator j) = 0 := zerothHomologyMk_eq_zero_iff.2
      (mem_zerothHomologyKernel_of_mem (hdeg ▸ one_pos) (G.generator_mem_grade j))
    have hx0 : G.generator j = 0 := hinj (hx.trans (map_zero (zerothHomologyMk 𝒜 d)).symm)
    rw [← hξj, hx0, map_zero]
    exact ξ.1.map_zero
  · exact hξj.symm.trans h

end DividedPowers.TateResolution
