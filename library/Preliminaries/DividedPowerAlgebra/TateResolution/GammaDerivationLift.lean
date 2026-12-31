/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.HomCohomology
public import Preliminaries.HomologicalAlgebra.ShortComplex.ModuleCatQuasiIso
public import Preliminaries.DifferentialGradedAlgebra.SemiFreeLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationQuasiIso

/-!
# Lifting chain Γ-derivations through a surjective quasi-isomorphism

For a graded divided power polynomial algebra $P\langle X\rangle$ with a differential and a
surjective quasi-isomorphism `β : U ⟶ V` of DG modules over it, every chain Γ-derivation
$P\langle X\rangle\to V$ lifts to a chain Γ-derivation $P\langle X\rangle\to U$, two liftings
differ by the differential of a Γ-derivation, and, when `U` vanishes in negative homological
degrees, a lifting of degree $-n$ can be prescribed on the variables of degree `n`.  The module `V`
is arbitrary; [Avr98, Lemma 6.2.6], where `V` is a complex of `S`-modules and the Γ-derivation into
`V` comes from the complex of Γ-indecomposables, is deduced in `GammaDerivationLiftIndecomposables`.

## Main results

* `…exists_isGammaDerivation_chain_comp_eq`: existence of liftings.
* `…exists_isGammaDerivation_sub_eq_differential`,
  `…exists_isGammaDerivation_sub_eq_differential_of_surjective`: uniqueness of liftings up to the
  differential of a Γ-derivation.
* `…exists_isGammaDerivation_chain_comp_eq_zero_of_generator`,
  `…exists_isGammaDerivation_chain_comp_eq_of_generator`: liftings with prescribed values on the
  variables of degree `n`.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`: a Γ-derivation of
homological degree `-n` has cohomological degree `n`, a chain Γ-derivation is a Γ-derivation `ϑ`
with `gammaDerivationDifferential d U n ϑ = 0`, and "`U` vanishes in negative homological degrees"
reads `∀ k, 0 < k → U.grading k = ⊥`. The Γ-derivations are the homogeneous maps on the DG module of
Γ-differentials ([Avr98, Proposition 6.2.3]), whose basis `dx` is ordered by the degrees of the
variables; the liftings with prescribed values come from the closed homogeneous maps on that basis
of `DifferentialGradedModule.exists_homogeneousMap_closed_comp_eq_zero_of_bijective_basisSum`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Lemma 6.2.6.

## Tags

divided powers, derivation, quasi-isomorphism, lifting
-/

public section

universe u v w

open CategoryTheory

namespace DividedPowers.TateResolution

open DifferentialGradedModule

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

namespace GradedDividedPowerPolynomial

variable [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]
  {U V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}

/-- A chain Γ-derivation `κ` into `V` is `β ∘ ϑ` for a chain Γ-derivation `ϑ` into `U`, for a
surjective quasi-isomorphism `β : U ⟶ V` (from [Avr98, Corollary 6.2.4]). -/
theorem exists_isGammaDerivation_chain_comp_eq (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {κ : A →ₗ[R] V.M} (hκ : G.IsGammaDerivation V.grading (-n) κ)
    (hκc : gammaDerivationDifferential d V n κ = 0) :
    ∃ ϑ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-n) ϑ ∧
      gammaDerivationDifferential d U n ϑ = 0 ∧ β.toFun ∘ₗ ϑ = κ := by
  obtain ⟨ϑ₀, h₀, hc₀, υ, hυ, hυd⟩ :=
    G.exists_isGammaDerivation_comp_sub_eq_differential d β hβq hκ hκc
  obtain ⟨υ', hυ', rfl⟩ := G.exists_isGammaDerivation_comp_eq d β hβ hυ
  have hd := hυ'.gammaDerivationDifferential G d
  rw [sub_add_cancel] at hd
  refine ⟨ϑ₀ + gammaDerivationDifferential d U (n - 1) υ', h₀.add hd, ?_, ?_⟩
  · rw [map_add, hc₀,
      gammaDerivationDifferential_gammaDerivationDifferential, add_zero]
  · rw [LinearMap.comp_add, comp_gammaDerivationDifferential, ← hυd, add_sub_cancel]

/-- Two chain Γ-derivations into `U` with the same composite with a quasi-isomorphism `β : U ⟶ V`
differ by the differential of a Γ-derivation. -/
theorem exists_isGammaDerivation_sub_eq_differential (β : U ⟶ V)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {ϑ ϑ' : A →ₗ[R] U.M} (h : G.IsGammaDerivation U.grading (-n) ϑ)
    (h' : G.IsGammaDerivation U.grading (-n) ϑ')
    (hc : gammaDerivationDifferential d U n ϑ = 0)
    (hc' : gammaDerivationDifferential d U n ϑ' = 0) (hβ : β.toFun ∘ₗ ϑ = β.toFun ∘ₗ ϑ') :
    ∃ υ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n - 1)) υ ∧
      ϑ - ϑ' = gammaDerivationDifferential d U (n - 1) υ :=
  G.exists_isGammaDerivation_eq_differential d β hβq (h.sub h')
    (by rw [map_sub, hc, hc', sub_zero])
    (G.isGammaDerivation_zero V.grading _)
    (by rw [LinearMap.comp_sub, hβ, sub_self, map_zero])

/-- Two chain Γ-derivations into `U` with the same composite with a surjective quasi-isomorphism
`β : U ⟶ V` differ by the differential of a Γ-derivation `υ` with `β ∘ υ = 0`. -/
theorem exists_isGammaDerivation_sub_eq_differential_of_surjective (β : U ⟶ V)
    (hβs : Function.Surjective β.toFun)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {ϑ ϑ' : A →ₗ[R] U.M} (h : G.IsGammaDerivation U.grading (-n) ϑ)
    (h' : G.IsGammaDerivation U.grading (-n) ϑ')
    (hc : gammaDerivationDifferential d U n ϑ = 0)
    (hc' : gammaDerivationDifferential d U n ϑ' = 0) (hβ : β.toFun ∘ₗ ϑ = β.toFun ∘ₗ ϑ') :
    ∃ υ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n - 1)) υ ∧
      ϑ - ϑ' = gammaDerivationDifferential d U (n - 1) υ ∧ β.toFun ∘ₗ υ = 0 := by
  obtain ⟨υ, hυ, hυd⟩ := G.exists_isGammaDerivation_sub_eq_differential d β hβq h h' hc hc' hβ
  obtain ⟨ω, hω, hωc, hωβ⟩ := G.exists_isGammaDerivation_chain_comp_eq d β hβs hβq
    (hυ.comp_hom β) (by
      rw [← comp_gammaDerivationDifferential, ← hυd, LinearMap.comp_sub, hβ, sub_self])
  exact ⟨υ - ω, hυ.sub hω, by rw [map_sub, hωc, sub_zero, hυd],
    by rw [LinearMap.comp_sub, hωβ, sub_self]⟩

/-- If `U` vanishes in negative homological degrees and `β : U ⟶ V` is a surjective
quasi-isomorphism, then for every family of elements $w_x\in U_0$ with $\beta(w_x)=0$, $x\in X_n$,
there is a chain Γ-derivation $\tau\colon P\langle X\rangle\to U$ of degree $-n$ with $\beta\tau=0$
and $\tau(x)=w_x$ for all $x\in X_n$. -/
theorem exists_isGammaDerivation_chain_comp_eq_zero_of_generator
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) (n : ℕ)
    (w : G.Variable → U.M) (hw : ∀ j, G.varDegree j = n → w j ∈ U.grading 0)
    (hβw : ∀ j, G.varDegree j = n → β.toFun (w j) = 0) :
    ∃ τ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n : ℤ)) τ ∧
      gammaDerivationDifferential d U n τ = 0 ∧ β.toFun ∘ₗ τ = 0 ∧
      ∀ j, G.varDegree j = n → τ (G.generator j) = w j := by
  have hdeg : ∀ j : G.Variable, -(G.varDegree j : ℤ) + n = 0 → G.varDegree j = n :=
    fun j hj ↦ by lia
  obtain ⟨T, hTc, hβT, hTw⟩ := exists_homogeneousMap_closed_comp_eq_zero_of_bijective_basisSum
    (deg := fun j : G.Variable ↦ -(G.varDegree j : ℤ))
    (fun j ↦ by
      have h := G.single_one_mem_gammaDifferentialsGrade j
      rwa [sub_zero] at h)
    (G.bijective_basisSum_gammaDifferentials d) (fun k hk ↦ cohomologicalGrade_of_pos 𝒜 hk)
    (G.gammaDifferentials_grading_eq_bot d) hU β hβ hβq (n : ℤ) w
    (fun j hj ↦ hw j (hdeg j hj)) fun j hj ↦ hβw j (hdeg j hj)
  refine ⟨_, mem_gammaDerivations.1 (G.compUniversalGammaDerivation d U n T).2, ?_, ?_,
    fun j hj ↦ ?_⟩
  · rw [G.gammaDerivationDifferential_compUniversalGammaDerivation d U T, hTc]
    exact LinearMap.zero_comp _
  · rw [← G.compUniversalGammaDerivation_compHomogeneousMap d β T]
    exact congrArg (· ∘ₗ _) hβT
  · rw [compUniversalGammaDerivation_apply, universalGammaDerivation_generator]
    exact hTw j (by rw [hj, neg_add_cancel])

/-- If `U` vanishes in negative homological degrees and `β : U ⟶ V` is a surjective
quasi-isomorphism, the lifting `ϑ` of a chain Γ-derivation `κ` of degree $-n$ into `V` can be chosen
with prescribed values $u_x\in U_0$, $\beta(u_x)=\kappa(x)$, on the variables `x` of degree `n`. -/
theorem exists_isGammaDerivation_chain_comp_eq_of_generator
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℕ}
    {κ : A →ₗ[R] V.M} (hκ : G.IsGammaDerivation V.grading (-(n : ℤ)) κ)
    (hκc : gammaDerivationDifferential d V n κ = 0) (u : G.Variable → U.M)
    (hu : ∀ j, G.varDegree j = n → u j ∈ U.grading 0)
    (hβu : ∀ j, G.varDegree j = n → β.toFun (u j) = κ (G.generator j)) :
    ∃ ϑ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n : ℤ)) ϑ ∧
      gammaDerivationDifferential d U n ϑ = 0 ∧ β.toFun ∘ₗ ϑ = κ ∧
      ∀ j, G.varDegree j = n → ϑ (G.generator j) = u j := by
  obtain ⟨ϑ₀, h₀, hc₀, rfl⟩ := G.exists_isGammaDerivation_chain_comp_eq d β hβ hβq hκ hκc
  obtain ⟨τ, hτ, hτc, hβτ, hτw⟩ := G.exists_isGammaDerivation_chain_comp_eq_zero_of_generator d
    hU β hβ hβq n (fun j ↦ u j - ϑ₀ (G.generator j))
    (fun j hj ↦ sub_mem (hu j hj) (by
      have h := h₀.map_mem (G.generator_mem_grade j)
      rwa [hj, sub_neg_eq_add, neg_add_cancel] at h))
    (fun j hj ↦ by rw [map_sub, hβu j hj, LinearMap.comp_apply, sub_self])
  exact ⟨ϑ₀ + τ, h₀.add hτ, by rw [map_add, hc₀, hτc, add_zero],
    by rw [LinearMap.comp_add, hβτ, add_zero],
    fun j hj ↦ by rw [LinearMap.add_apply, hτw j hj, add_sub_cancel]⟩

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
