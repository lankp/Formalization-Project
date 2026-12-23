/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaDifferentialsUniversal
import FourierMukai.Tags.Attribute

/-!
# The differential of the Γ-derivations

For a graded divided power polynomial algebra $P\langle X\rangle$ with a differential `∂` and a
DG module `U` over it, the Γ-derivations $P\langle X\rangle\to U$ form a complex
$\mathrm{Der}^\gamma_P(P\langle X\rangle,U)$ with the differential
$\vartheta\mapsto\partial\circ\vartheta-(-1)^{|\vartheta|}\vartheta\circ\partial$
([Avr98, Proposition 6.2.3 (4) and Corollary 6.2.4]). This file defines that differential on
linear maps and matches it with the differential of the homogeneous maps on the DG module of
Γ-differentials under the bijection $\beta\mapsto\beta\circ d$ of [Avr98, Proposition 6.2.3 (4)].

## Main definitions

* `DividedPowers.TateResolution.gammaDerivationDifferential`: the map
  $\vartheta\mapsto\partial\circ\vartheta-(-1)^n\vartheta\circ\partial$ on linear maps
  $P\langle X\rangle\to U$, for `ϑ` of cohomological degree `n`.

## Main results

* `…compUniversalGammaDerivation_homogeneousMapDifferential_eq`: under $\beta\mapsto\beta\circ d$
  the differential of homogeneous maps is the differential of Γ-derivations.
* `…IsGammaDerivation.gammaDerivationDifferential`: the differential of a Γ-derivation of
  homological degree `-n` is a Γ-derivation of homological degree `-(n + 1)`.
* `…eq_of_comp_universalGammaDerivation_eq`: an `A`-linear map on the module of Γ-differentials is
  determined by its composite with the universal Γ-derivation.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`: a Γ-derivation of
homological degree `-n` has cohomological degree `n`. The complex of Γ-derivations is not
bundled; a chain Γ-derivation is a Γ-derivation `ϑ` with `gammaDerivationDifferential d U n ϑ = 0`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 6.2.3 and Corollary 6.2.4.

## Tags

divided powers, derivation, Γ-differentials, differential
-/

universe u v w t

namespace DividedPowers.TateResolution

open DifferentialGradedModule

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

/-- The differential $\partial\circ\vartheta-(-1)^{|\vartheta|}\vartheta\circ\partial$ of a
linear map `ϑ : P⟨X⟩ → U` of cohomological degree `n` into a DG module `U` over `A = P⟨X⟩`
with differential `d`: the differential of the complex
$\mathrm{Der}^\gamma_P(P\langle X\rangle,U)$ of [Avr98, Proposition 6.2.3 (4)]. -/
def gammaDerivationDifferential (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
    (U : DifferentialGradedModule.{u, w, t} (regradedDifferentialGradedAlgebra 𝒜 d)) (n : ℤ)
    (ϑ : A →ₗ[R] U.M) : A →ₗ[R] U.M :=
  U.d ∘ₗ ϑ - DifferentialGraded.gradedSign R n • (ϑ ∘ₗ d)

/-- The differential of `ϑ` of cohomological degree `n` at `a` is
$\partial(\vartheta(a))-(-1)^n\vartheta(\partial a)$. -/
theorem gammaDerivationDifferential_apply (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
    (U : DifferentialGradedModule.{u, w, t} (regradedDifferentialGradedAlgebra 𝒜 d)) (n : ℤ)
    (ϑ : A →ₗ[R] U.M) (a : A) :
    gammaDerivationDifferential d U n ϑ a =
      U.d (ϑ a) - DifferentialGraded.gradedSign R n • ϑ (d a) :=
  rfl

section Differential

variable (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
  {U V : DifferentialGradedModule.{u, w, t} (regradedDifferentialGradedAlgebra 𝒜 d)}

/-- The differential of the maps `P⟨X⟩ → U` is additive. -/
theorem gammaDerivationDifferential_add (n : ℤ) (ϑ ϑ' : A →ₗ[R] U.M) :
    gammaDerivationDifferential d U n (ϑ + ϑ') =
      gammaDerivationDifferential d U n ϑ + gammaDerivationDifferential d U n ϑ' := by
  simp only [gammaDerivationDifferential, LinearMap.comp_add, LinearMap.add_comp, smul_add]
  abel

/-- The differential of the maps `P⟨X⟩ → U` commutes with differences. -/
theorem gammaDerivationDifferential_sub (n : ℤ) (ϑ ϑ' : A →ₗ[R] U.M) :
    gammaDerivationDifferential d U n (ϑ - ϑ') =
      gammaDerivationDifferential d U n ϑ - gammaDerivationDifferential d U n ϑ' := by
  simp only [gammaDerivationDifferential, LinearMap.comp_sub, LinearMap.sub_comp, smul_sub]
  abel

variable (U) in
/-- The differential of the zero map is zero. -/
@[simp]
theorem gammaDerivationDifferential_zero (n : ℤ) :
    gammaDerivationDifferential d U n (0 : A →ₗ[R] U.M) = 0 := by
  simp [gammaDerivationDifferential]

/-- The differential of the maps `P⟨X⟩ → U` has square zero. -/
theorem gammaDerivationDifferential_gammaDerivationDifferential (n : ℤ) (υ : A →ₗ[R] U.M) :
    gammaDerivationDifferential d U n (gammaDerivationDifferential d U (n - 1) υ) = 0 := by
  ext a
  have hs : DifferentialGraded.gradedSign R n = -DifferentialGraded.gradedSign R (n - 1) := by
    rw [← DifferentialGraded.gradedSign_succ, sub_add_cancel]
  have hdd : U.d (U.d (υ a)) = 0 := LinearMap.congr_fun U.d_comp_d (υ a)
  rw [gammaDerivationDifferential_apply, gammaDerivationDifferential_apply,
    gammaDerivationDifferential_apply, map_sub, map_smul, hdd,
    IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜), map_zero, smul_zero, sub_zero, hs, zero_sub,
    neg_smul, sub_neg_eq_add, neg_add_cancel, LinearMap.zero_apply]

/-- The differential of the maps `P⟨X⟩ → U` is compatible with the composition with a
homomorphism of DG modules. -/
theorem comp_gammaDerivationDifferential (β : U ⟶ V) (n : ℤ) (ϑ : A →ₗ[R] U.M) :
    β.toFun ∘ₗ gammaDerivationDifferential d U n ϑ =
      gammaDerivationDifferential d V n (β.toFun ∘ₗ ϑ) := by
  ext a
  rw [LinearMap.comp_apply, gammaDerivationDifferential_apply, gammaDerivationDifferential_apply,
    map_sub, map_smul, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (· - _) (LinearMap.congr_fun β.map_d (ϑ a))

/-- The Leibniz rule for the action $(b\alpha)(b')=b\,\alpha(b')$ of a homogeneous element `b` on
the maps `P⟨X⟩ → U`: the differential of $b\vartheta$ is
$\partial(b)\vartheta+(-1)^{|b|}b\,\partial(\vartheta)$. -/
theorem gammaDerivationDifferential_leftSMulLinear_comp (n : ℤ) (ϑ : A →ₗ[R] U.M) {i : ℕ} {b : A}
    (hb : b ∈ 𝒜 i) :
    gammaDerivationDifferential d U (n - i) (leftSMulLinear 𝒜 U.grading b ∘ₗ ϑ) =
      leftSMulLinear 𝒜 U.grading (d b) ∘ₗ ϑ +
        (-1 : R) ^ i • (leftSMulLinear 𝒜 U.grading b ∘ₗ gammaDerivationDifferential d U n ϑ) := by
  have hs : DifferentialGraded.gradedSign R (n - i) =
      (-1) ^ i * DifferentialGraded.gradedSign R n := by
    rw [sub_eq_add_neg, DifferentialGraded.gradedSign_add, mul_comm, DifferentialGraded.gradedSign,
      Int.natAbs_neg, Int.natAbs_natCast]
  ext a
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    gammaDerivationDifferential_apply, map_sub, map_smul]
  rw [leftSMulLinear_apply, d_leftSMul U hb, hs, smul_sub, mul_smul, add_sub_assoc]
  rfl

end Differential

namespace GradedDividedPowerPolynomial

variable [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
  [IsCompatibleWithDifferential γ d]
  (U : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d))

/-- The differential of the Γ-derivation $\beta\circ d$ attached to a homogeneous map `β` of
degree `n` on the module of Γ-differentials is the composite of the differential of `β` with
the universal Γ-derivation. -/
theorem gammaDerivationDifferential_compUniversalGammaDerivation {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    gammaDerivationDifferential d U n (G.compUniversalGammaDerivation d U n β).1 =
      (homogeneousMapDifferential _ β).1 ∘ₗ
        ((G.gammaDifferentialsEquiv d).symm : _ →ₗ[R] _) ∘ₗ G.universalGammaDerivation :=
  (G.compUniversalGammaDerivation_homogeneousMapDifferential d U β).symm

/-- A homogeneous map `β` on the module of Γ-differentials is closed exactly when the Γ-derivation
$\beta\circ d$ is a chain Γ-derivation. -/
theorem homogeneousMapDifferential_eq_zero_iff {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    homogeneousMapDifferential _ β = 0 ↔
      gammaDerivationDifferential d U n (G.compUniversalGammaDerivation d U n β).1 = 0 := by
  rw [← (G.bijective_comp_universalGammaDerivation d U (n + 1)).1.eq_iff, map_zero,
    Subtype.ext_iff, G.compUniversalGammaDerivation_homogeneousMapDifferential d U β]
  rfl

/-- **Proposition 6.2.3 (4)** [Avr98], compatibility with the differentials: under the bijection
$\beta\mapsto\beta\circ d$ the differential of the homogeneous maps on the module of
Γ-differentials is the differential of the Γ-derivations. -/
theorem compUniversalGammaDerivation_homogeneousMapDifferential_eq {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    (G.compUniversalGammaDerivation d U (n + 1) (homogeneousMapDifferential _ β)).1 =
      gammaDerivationDifferential d U n (G.compUniversalGammaDerivation d U n β).1 :=
  G.compUniversalGammaDerivation_homogeneousMapDifferential d U β

variable {U}

/-- **Remark 6.2.2** [Avr98], the differential of a Γ-derivation. The differential
$\partial\vartheta-(-1)^n\vartheta\partial$ of a Γ-derivation `ϑ` of cohomological degree `n` into a
DG module is a Γ-derivation of cohomological degree `n + 1`.

Source statement: "If $U$ is a DG module over $A\langle X\rangle$, and $\vartheta$ is an $A$–linear
Γ-derivation, then so is $\partial\vartheta-(-1)^{|\vartheta|}\vartheta\partial$".

The conventions (right modules, cohomological degrees, a Γ-derivation of homological degree `-n`
having cohomological degree `n`) are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.2" "(the differential), coefficients in degree 0, variables in positive degree"]
theorem IsGammaDerivation.gammaDerivationDifferential {n : ℤ} {ϑ : A →ₗ[R] U.M}
    (h : G.IsGammaDerivation U.grading (-n) ϑ) :
    G.IsGammaDerivation U.grading (-(n + 1)) (gammaDerivationDifferential d U n ϑ) := by
  exact h.comp_sub_smul_comp (fun hv ↦ U.d_mem _ _ hv) fun {p v i a} hv _ ↦ by
    have hl := leibniz_apply U p v hv a
    rwa [← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow] at hl

/-- A linear map on the module of Γ-differentials commuting with the right action is determined
by its composite with the universal Γ-derivation. -/
theorem eq_of_comp_universalGammaDerivation_eq {f f' : (G.gammaDifferentials d).M →ₗ[R] U.M}
    (hf : ∀ (a : A) (x : (G.gammaDifferentials d).M),
      f (MulOpposite.op a • x) = MulOpposite.op a • f x)
    (hf' : ∀ (a : A) (x : (G.gammaDifferentials d).M),
      f' (MulOpposite.op a • x) = MulOpposite.op a • f' x)
    (h : f ∘ₗ ((G.gammaDifferentialsEquiv d).symm : _ →ₗ[R] _) ∘ₗ G.universalGammaDerivation =
      f' ∘ₗ ((G.gammaDifferentialsEquiv d).symm : _ →ₗ[R] _) ∘ₗ G.universalGammaDerivation) :
    f = f' := by
  refine LinearMap.ext ?_
  intro (c : G.Variable →₀ A)
  induction c using Finsupp.induction_linear with
  | zero => exact f.map_zero.trans f'.map_zero.symm
  | add c c' hc hc' => exact (f.map_add _ _).trans ((congrArg₂ _ hc hc').trans
      (f'.map_add _ _).symm)
  | single j b =>
    rw [← G.universalGammaDerivation_generator_smul j b]
    exact (hf b _).trans ((congrArg _ (LinearMap.congr_fun h _)).trans (hf' b _).symm)

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
