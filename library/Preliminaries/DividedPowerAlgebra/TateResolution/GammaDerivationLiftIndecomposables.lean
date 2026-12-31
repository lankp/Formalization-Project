/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaIndecomposablesHom
public import Preliminaries.Tags.Attribute

/-!
# Lifting chain maps on the complex of Γ-indecomposables to chain Γ-derivations

For a graded divided power polynomial algebra $P\langle X\rangle$ over a commutative ring `P` with a
differential, $S=H_0(P\langle X\rangle)$, and a surjective quasi-isomorphism `β : U ⟶ V` onto a
complex `V` of `S`-modules, every chain map $\xi\colon\mathrm{Ind}^\gamma_PP\langle X\rangle\to V$
is covered by a chain Γ-derivation $\vartheta\colon P\langle X\rangle\to U$ with
$\beta\vartheta=\xi\pi$, unique up to the differential of a Γ-derivation ([Avr98, Lemma 6.2.6]).

## Main results

* `…exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk`: existence.
* `…exists_isGammaDerivation_sub_eq_differential_of_gammaIndecomposablesMk`: uniqueness up to
  homotopy.
* `…exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk_of_generator`: liftings with
  prescribed values on the variables of degree `n`.

## Implementation notes

The Γ-derivation $\xi\pi$ is a chain Γ-derivation by the isomorphism
$\mathrm{Hom}_S(\mathrm{Ind}^\gamma_PP\langle X\rangle,V)\cong\mathrm{Der}^\gamma_P(P\langle
X\rangle,V)$ of `GammaIndecomposablesHom`, and it is lifted along `β` by
`exists_isGammaDerivation_comp_eq`: a chain Γ-derivation into the target of a surjective
quasi-isomorphism lifts to its source ([Avr98, Corollary 6.2.4]).  The conventions are those of the
module docstring of `GammaDerivation`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Lemma 6.2.6.

## Tags

divided powers, derivation, quasi-isomorphism, lifting, indecomposables
-/

public section

universe u v w

open CategoryTheory DifferentialGradedModule

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]
  {U V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}

/-- For a chain map `ξ` on the complex of Γ-indecomposables, $\xi\pi$ is a chain Γ-derivation
([Avr98, proof of Lemma 6.2.6]). -/
theorem gammaDerivationDifferential_comp_gammaIndecomposablesMk_eq_zero {n : ℤ}
    {ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n}
    (hξ : homogeneousMapDifferential _ ξ = 0) :
    gammaDerivationDifferential d V n (ξ.1 ∘ₗ G.gammaIndecomposablesMk d) = 0 := by
  rw [← compGammaIndecomposablesMk_val, gammaDerivationDifferential_compGammaIndecomposablesMk, hξ,
    compGammaIndecomposablesMk_val]
  exact LinearMap.zero_comp _

/-- For a homogeneous map `ξ` of cohomological degree `n` on the complex of Γ-indecomposables,
$\xi\pi$ is a Γ-derivation of homological degree `-n`. -/
theorem isGammaDerivation_comp_gammaIndecomposablesMk {n : ℤ}
    (ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n) :
    G.IsGammaDerivation V.grading (-n) (ξ.1 ∘ₗ G.gammaIndecomposablesMk d) :=
  G.compGammaIndecomposablesMk_val d V ξ ▸
    mem_gammaDerivations.1 (G.compGammaIndecomposablesMk d V n ξ).2

/-- **Lemma 6.2.6** [Avr98], existence. For a surjective quasi-isomorphism `β : U ⟶ V` and a chain
map `ξ` on the complex of Γ-indecomposables with values in `V` there is a chain Γ-derivation `ϑ`
into `U` with $\beta\vartheta=\xi\pi$.

Source statement: "Let $V$ be a complex of $S$–modules, let $U$ a DG module over $A$ with $U_i=0$
for $i<0$, and let $\beta\colon U\to V$ a surjective quasi-isomorphism. For each chain map
$\xi\colon\mathrm{Ind}^\gamma_AA\langle X\rangle\to V$ of degree $-n$ there exists a degree $-n$
chain Γ-derivation $\vartheta\colon A\langle X\rangle\to U$ such that $\beta\vartheta=\xi\pi$; any
two such derivations are homotopic by a homotopy that is itself an $A$–linear Γ-derivation.
Furthermore, for each family $\{u_x\in U_0\mid\beta(u_x)=\xi(x)\text{ for }x\in X_n\}\subseteq U$
there is a chain Γ-derivation $\vartheta$, satisfying $\vartheta(x)=u_x$ for all $x\in X_n$."

The Lean statement: `U` and `V` are DG modules over $P\langle X\rangle$. The complexes of
`S`-modules are the `V` on which the elements of positive degree of $P\langle X\rangle$ act by zero;
the statement holds for every `V`. The chain map `ξ` of degree $-n$ is a homogeneous map of
cohomological degree `n` on `gammaIndecomposables` with zero differential, and `π` is
`gammaIndecomposablesMk`. The conventions (right modules, cohomological degrees, a Γ-derivation of
homological degree `-n` having cohomological degree `n`) are those of the module docstring of
`GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.6" "(existence), coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk (β : U ⟶ V)
    (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n}
    (hξ : homogeneousMapDifferential _ ξ = 0) :
    ∃ ϑ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-n) ϑ ∧
      gammaDerivationDifferential d U n ϑ = 0 ∧
      β.toFun ∘ₗ ϑ = ξ.1 ∘ₗ G.gammaIndecomposablesMk d :=
  G.exists_isGammaDerivation_chain_comp_eq d β hβ hβq
    (G.isGammaDerivation_comp_gammaIndecomposablesMk d ξ)
    (G.gammaDerivationDifferential_comp_gammaIndecomposablesMk_eq_zero d hξ)

/-- **Lemma 6.2.6** [Avr98], uniqueness. Two chain Γ-derivations `ϑ`, `ϑ'` into `U` with
$\beta\vartheta=\xi\pi=\beta\vartheta'$ differ by the differential of a Γ-derivation.

Source statement: "Let $V$ be a complex of $S$–modules, let $U$ a DG module over $A$ with $U_i=0$
for $i<0$, and let $\beta\colon U\to V$ a surjective quasi-isomorphism. For each chain map
$\xi\colon\mathrm{Ind}^\gamma_AA\langle X\rangle\to V$ of degree $-n$ there exists a degree $-n$
chain Γ-derivation $\vartheta\colon A\langle X\rangle\to U$ such that $\beta\vartheta=\xi\pi$; any
two such derivations are homotopic by a homotopy that is itself an $A$–linear Γ-derivation.
Furthermore, for each family $\{u_x\in U_0\mid\beta(u_x)=\xi(x)\text{ for }x\in X_n\}\subseteq U$
there is a chain Γ-derivation $\vartheta$, satisfying $\vartheta(x)=u_x$ for all $x\in X_n$."

This is the clause "any two such derivations are homotopic by a homotopy that is itself an
$A$–linear Γ-derivation": the homotopy is the Γ-derivation `υ`, and the two derivations differ by
its differential $\partial\upsilon-(-1)^{n-1}\upsilon\partial$. The Lean statement: `U` and `V` are
DG modules over $P\langle X\rangle$. The complexes of `S`-modules are the `V` on which the elements
of positive degree of $P\langle X\rangle$ act by zero; the statement holds for every `V`. The chain
map `ξ` of degree $-n$ is a homogeneous map of cohomological degree `n` on `gammaIndecomposables`
with zero differential, and `π` is `gammaIndecomposablesMk`. The conventions (right modules,
cohomological degrees, a Γ-derivation of homological degree `-n` having cohomological degree `n`)
are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.6" "(uniqueness), coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_sub_eq_differential_of_gammaIndecomposablesMk (β : U ⟶ V)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n}
    {ϑ ϑ' : A →ₗ[R] U.M} (h : G.IsGammaDerivation U.grading (-n) ϑ)
    (h' : G.IsGammaDerivation U.grading (-n) ϑ')
    (hc : gammaDerivationDifferential d U n ϑ = 0)
    (hc' : gammaDerivationDifferential d U n ϑ' = 0)
    (hξ : β.toFun ∘ₗ ϑ = ξ.1 ∘ₗ G.gammaIndecomposablesMk d)
    (hξ' : β.toFun ∘ₗ ϑ' = ξ.1 ∘ₗ G.gammaIndecomposablesMk d) :
    ∃ υ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n - 1)) υ ∧
      ϑ - ϑ' = gammaDerivationDifferential d U (n - 1) υ :=
  G.exists_isGammaDerivation_sub_eq_differential d β hβq h h' hc hc' (hξ.trans hξ'.symm)

/-- **Lemma 6.2.6** [Avr98], "Furthermore". If `U` vanishes in negative homological degrees, the
chain Γ-derivation `ϑ` with $\beta\vartheta=\xi\pi$, for a chain map `ξ` of degree $-n$, can be
chosen with prescribed values $u_x\in U_0$, $\beta(u_x)=\xi(x)$, on the variables `x` of degree `n`.

Source statement: "Let $V$ be a complex of $S$–modules, let $U$ a DG module over $A$ with $U_i=0$
for $i<0$, and let $\beta\colon U\to V$ a surjective quasi-isomorphism. For each chain map
$\xi\colon\mathrm{Ind}^\gamma_AA\langle X\rangle\to V$ of degree $-n$ there exists a degree $-n$
chain Γ-derivation $\vartheta\colon A\langle X\rangle\to U$ such that $\beta\vartheta=\xi\pi$; any
two such derivations are homotopic by a homotopy that is itself an $A$–linear Γ-derivation.
Furthermore, for each family $\{u_x\in U_0\mid\beta(u_x)=\xi(x)\text{ for }x\in X_n\}\subseteq U$
there is a chain Γ-derivation $\vartheta$, satisfying $\vartheta(x)=u_x$ for all $x\in X_n$."

This is the last sentence. The Lean statement: `U` and `V` are DG modules over $P\langle X\rangle$.
The complexes of `S`-modules are the `V` on which the elements of positive degree of $P\langle
X\rangle$ act by zero; the statement holds for every `V`. The chain map `ξ` of degree $-n$ is a
homogeneous map of cohomological degree `n` on `gammaIndecomposables` with zero differential, and
`π` is `gammaIndecomposablesMk`. The conventions (right modules, cohomological degrees, a
Γ-derivation of homological degree `-n` having cohomological degree `n`) are those of the module
docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.6" "(Furthermore), coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_comp_eq_comp_gammaIndecomposablesMk_of_generator
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℕ}
    {ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n}
    (hξ : homogeneousMapDifferential _ ξ = 0) (u : G.Variable → U.M)
    (hu : ∀ j, G.varDegree j = n → u j ∈ U.grading 0)
    (hβu : ∀ j, G.varDegree j = n →
      β.toFun (u j) = ξ.1 (G.gammaIndecomposablesMk d (G.generator j))) :
    ∃ ϑ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n : ℤ)) ϑ ∧
      gammaDerivationDifferential d U n ϑ = 0 ∧
      β.toFun ∘ₗ ϑ = ξ.1 ∘ₗ G.gammaIndecomposablesMk d ∧
      ∀ j, G.varDegree j = n → ϑ (G.generator j) = u j :=
  G.exists_isGammaDerivation_chain_comp_eq_of_generator d hU β hβ hβq
    (G.isGammaDerivation_comp_gammaIndecomposablesMk d ξ)
    (G.gammaDerivationDifferential_comp_gammaIndecomposablesMk_eq_zero d hξ) u hu hβu

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
