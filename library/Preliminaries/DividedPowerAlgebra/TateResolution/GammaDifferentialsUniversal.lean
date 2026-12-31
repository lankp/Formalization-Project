/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.HomogeneousMapComp
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModule
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationSubmodule
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDifferentials
public import Preliminaries.Tags.Attribute

/-!
# The universal property of the DG module of Γ-differentials

For a graded divided power polynomial algebra $P\langle X\rangle$ with a differential, the DG
module $\mathrm{Diff}^\gamma_PP\langle X\rangle$ of Γ-differentials and a DG module `U` over
$P\langle X\rangle$, composition with the universal Γ-derivation `d` is an isomorphism from the
homogeneous linear maps $\mathrm{Diff}^\gamma_PP\langle X\rangle\to U$ of each degree onto the
Γ-derivations $P\langle X\rangle\to U$, linear over $P\langle X\rangle$, compatible with the
differentials and natural in `U` ([Avr98, Proposition 6.2.3 (4)]).

## Main definitions

* `…GradedDividedPowerPolynomial.compUniversalGammaDerivation`: the map $\beta\mapsto\beta\circ d$,
  and `…homogeneousMapEquivGammaDerivations`: the isomorphism it is.
* `…GradedDividedPowerPolynomial.gammaDifferentialsLift`: the inverse
  $\vartheta\mapsto\tilde\vartheta$.

## Main results

* `…homogeneousMapEquivGammaDerivations_symm_apply_sum`: the printed formula for the inverse.
* `…homogeneousMapEquivGammaDerivations_leftSMul`: the isomorphism is linear over
  $P\langle X\rangle$.
* `…compUniversalGammaDerivation_homogeneousMapDifferential`: it is compatible with the
  differentials.
* `…compUniversalGammaDerivation_compHomogeneousMap`: it is natural in `U`.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`. A homogeneous `A`-linear
map of cohomological degree `n` (AxiomMath's `DifferentialGradedModule.HomogeneousMap`)
corresponds to a Γ-derivation of homological degree `-n`. The differential of a homogeneous map
`β` of degree `n` is AxiomMath's `DifferentialGradedModule.homogeneousMapDifferential`,
$\partial\circ\beta-(-1)^n\beta\circ\partial$, so the cocycles correspond to the chain
Γ-derivations. With the right action the printed inverse
$\tilde\vartheta(\sum_xa_xdx)=\sum_x(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$ reads
$\tilde\vartheta(\sum_xdx\cdot c_x)=\sum_x\vartheta(x)\cdot c_x$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 6.2.3.

## Tags

divided powers, derivation, Γ-differentials, universal property
-/

@[expose] public section

universe u v w

namespace DividedPowers.TateResolution

namespace GradedDividedPowerPolynomial

open DifferentialGradedModule

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]
  (U : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d))

/-- The composite $\beta\circ d$ of the universal Γ-derivation with a homogeneous `A`-linear
map `β` of cohomological degree `n` on the module of Γ-differentials is a Γ-derivation of
homological degree `-n`. -/
theorem isGammaDerivation_comp_universalGammaDerivation {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    G.IsGammaDerivation U.grading (-n)
      (β.1 ∘ₗ ((G.gammaDifferentialsEquiv d).symm : _ →ₗ[R] _) ∘ₗ G.universalGammaDerivation) where
  map_coefficient p := by
    simp [G.isGammaDerivation_universalGammaDerivation.map_coefficient]
  map_mem {m x} hx := by
    have h := β.2.1 _ _ (G.isGammaDerivation_universalGammaDerivation.map_mem hx)
    rwa [sub_zero, ← sub_neg_eq_add] at h
  map_mul {i j x y} hx hy := by
    have h := congrArg β.1 (G.isGammaDerivation_universalGammaDerivation.map_mul hx hy)
    exact h.trans ((β.1.map_add _ _).trans
      (congrArg₂ _ (β.2.2 y _) ((β.1.map_smul _ _).trans (congrArg _ (β.2.2 x _)))))
  map_dpow_generator j hj k hk :=
    (congrArg β.1 (G.isGammaDerivation_universalGammaDerivation.map_dpow_generator j hj hk)).trans
      (β.2.2 _ _)

/-- The map $\beta\mapsto\beta\circ d$, for the universal Γ-derivation `d`, from the homogeneous
`A`-linear maps of cohomological degree `n` on the module of Γ-differentials to the Γ-derivations
of homological degree `-n` ([Avr98, Proposition 6.2.3 (4)]). -/
noncomputable def compUniversalGammaDerivation (n : ℤ) :
    HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n →ₗ[R]
      G.gammaDerivations U.grading (-n) where
  toFun β := ⟨_, mem_gammaDerivations.2 (G.isGammaDerivation_comp_universalGammaDerivation d U β)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Γ-derivation attached to `β` is the composite of `β` with the universal Γ-derivation. -/
theorem compUniversalGammaDerivation_val {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    (G.compUniversalGammaDerivation d U n β).1 =
      β.1 ∘ₗ ((G.gammaDifferentialsEquiv d).symm : _ →ₗ[R] _) ∘ₗ G.universalGammaDerivation :=
  rfl

/-- The Γ-derivation $\beta\circ d$ has the values $\beta(d(a))$. -/
@[simp]
theorem compUniversalGammaDerivation_apply {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n)
    (a : A) :
    (G.compUniversalGammaDerivation d U n β).1 a =
      β.1 ((G.gammaDifferentialsEquiv d).symm (G.universalGammaDerivation a)) :=
  rfl

/-- The inverse $\vartheta\mapsto\tilde\vartheta$ of [Avr98, Proposition 6.2.3 (4)]:
$\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$, which
with the right action reads $\tilde\vartheta(\sum_xdx\cdot c_x)=\sum_x\vartheta(x)\cdot c_x$. -/
noncomputable def gammaDifferentialsLift (ϑ : A →ₗ[R] U.M) :
    (G.gammaDifferentials d).M →ₗ[R] U.M :=
  LinearMap.comp (M₂ := G.Variable →₀ A)
    (Finsupp.lsum ℕ fun j ↦ ((toSpanSingleton (ϑ (G.generator j))).restrictScalars R : A →ₗ[R] U.M))
    (G.gammaDifferentialsEquiv d).toLinearMap

variable {U}

/-- The map $\tilde\vartheta$ is $\sum_xdx\cdot c_x\mapsto\sum_x\vartheta(x)\cdot c_x$. -/
theorem gammaDifferentialsLift_eq_basisSum (ϑ : A →ₗ[R] U.M) (v : (G.gammaDifferentials d).M) :
    G.gammaDifferentialsLift d U ϑ v =
      basisSum U (fun j ↦ ϑ (G.generator j)) (G.gammaDifferentialsEquiv d v) :=
  rfl

/-- The map $\tilde\vartheta$ sends $dx\cdot b$ to $\vartheta(x)\cdot b$. -/
theorem gammaDifferentialsLift_single (ϑ : A →ₗ[R] U.M) (j : G.Variable) (b : A) :
    G.gammaDifferentialsLift d U ϑ ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j b)) =
      MulOpposite.op b • ϑ (G.generator j) :=
  basisSum_single U _ j b

/-- The map $\tilde\vartheta$ is linear for the right action. -/
theorem gammaDifferentialsLift_smul (ϑ : A →ₗ[R] U.M) (a : A)
    (v : (G.gammaDifferentials d).M) :
    G.gammaDifferentialsLift d U ϑ (MulOpposite.op a • v) =
      MulOpposite.op a • G.gammaDifferentialsLift d U ϑ v :=
  (basisSum U fun j ↦ ϑ (G.generator j)).map_smul (MulOpposite.op a) v

/-- For a Γ-derivation `ϑ` of homological degree `-n`, the map $\tilde\vartheta$ raises
cohomological degrees by `n`. -/
theorem gammaDifferentialsLift_mem {n : ℤ} {ϑ : A →ₗ[R] U.M}
    (hϑ : G.IsGammaDerivation U.grading (-n) ϑ) {i : ℤ} {v : (G.gammaDifferentials d).M}
    (hv : v ∈ (G.gammaDifferentials d).grading i) :
    G.gammaDifferentialsLift d U ϑ v ∈ U.grading (i + n) :=
  basisSum_mem_grading (deg := fun j ↦ -(G.varDegree j : ℤ))
    (fun j ↦ by
      have h := hϑ.map_mem (G.generator_mem_grade j)
      rwa [sub_neg_eq_add] at h)
    fun j ↦ by
      rw [sub_neg_eq_add]
      exact hv j

variable (U)

/-- The map $\beta\mapsto\beta\circ d$ is bijective, with inverse
$\vartheta\mapsto\tilde\vartheta$ ([Avr98, Proposition 6.2.3 (4)]). -/
theorem bijective_comp_universalGammaDerivation (n : ℤ) :
    Function.Bijective (G.compUniversalGammaDerivation d U n) := by
  refine ⟨fun β β' h ↦ Subtype.ext (LinearMap.ext ?_), fun ϑ ↦ ?_⟩
  · have h' : ∀ a, β.1 _ = β'.1 _ := fun a ↦ LinearMap.congr_fun (Subtype.ext_iff.1 h) a
    intro (c : G.Variable →₀ A)
    induction c using Finsupp.induction_linear with
    | zero => exact (β.1.map_zero).trans (β'.1.map_zero).symm
    | add c c' hc hc' => exact (β.1.map_add _ _).trans ((congrArg₂ _ hc hc').trans
        (β'.1.map_add _ _).symm)
    | single j b =>
      rw [← G.universalGammaDerivation_generator_smul j b]
      exact (β.2.2 b _).trans ((congrArg _ (h' _)).trans (β'.2.2 b _).symm)
  · refine ⟨⟨G.gammaDifferentialsLift d U ϑ.1, fun i v hv ↦
      G.gammaDifferentialsLift_mem d (mem_gammaDerivations.1 ϑ.2) hv,
      fun a v ↦ G.gammaDifferentialsLift_smul d ϑ.1 a v⟩, Subtype.ext ?_⟩
    refine (G.isGammaDerivation_comp_universalGammaDerivation d U _).ext_of_generator
      (mem_gammaDerivations.1 ϑ.2) fun j ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, universalGammaDerivation_generator]
    exact (G.gammaDifferentialsLift_single d ϑ.1 j 1).trans (one_smul _ _)

/-- **Proposition 6.2.3 (4)** [Avr98], the isomorphism. The map $\beta\mapsto\beta\circ d$ is an
isomorphism from the homogeneous `A`-linear maps of cohomological degree `n` on the DG module of
Γ-differentials onto the Γ-derivations of homological degree `-n`.

Source statement: "(4) The map $\beta\mapsto\beta\circ d$ is a natural in $U$ isomorphism
$\mathrm{Hom}_{A\langle X\rangle}(\mathrm{Diff}^\gamma_AA\langle X\rangle,U)\to
\mathrm{Der}^\gamma_A(A\langle X\rangle,U)$ of DG modules over $A\langle X\rangle$, with inverse
given by $\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$."

The complexes $\mathrm{Hom}$ and $\mathrm{Der}^\gamma$ are not bundled: this is the isomorphism of
modules over the ground ring in each degree `n`, between AxiomMath's
`DifferentialGradedModule.HomogeneousMap` and `gammaDerivations`. It is an isomorphism of DG modules
over $A\langle X\rangle$: it is linear for the action $(b\alpha)(v)=b\,\alpha(v)$ of $A\langle
X\rangle$ by `homogeneousMapEquivGammaDerivations_leftSMul`, and compatible with the differentials
by `compUniversalGammaDerivation_homogeneousMapDifferential`. It is natural in $U$ by
`compUniversalGammaDerivation_compHomogeneousMap`, and its inverse is given by the printed formula
by `homogeneousMapEquivGammaDerivations_symm_apply_sum`. The conventions (right modules,
cohomological degrees, a Γ-derivation of homological degree `-n` having cohomological degree `n`)
are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(4), coefficients in degree 0, variables in positive degree"]
noncomputable def homogeneousMapEquivGammaDerivations (n : ℤ) :
    HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n ≃ₗ[R]
      G.gammaDerivations U.grading (-n) :=
  LinearEquiv.ofBijective (G.compUniversalGammaDerivation d U n)
    (G.bijective_comp_universalGammaDerivation d U n)

/-- The isomorphism between homogeneous maps on the module of Γ-differentials and Γ-derivations is
$\beta\mapsto\beta\circ d$. -/
@[simp]
theorem homogeneousMapEquivGammaDerivations_apply {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    G.homogeneousMapEquivGammaDerivations d U n β = G.compUniversalGammaDerivation d U n β :=
  rfl

/-- The inverse of $\beta\mapsto\beta\circ d$ maps a Γ-derivation $\vartheta$ to the linear map
$\tilde\vartheta$ with $\tilde\vartheta(dx)=\vartheta(x)$. -/
theorem homogeneousMapEquivGammaDerivations_symm_val {n : ℤ}
    (ϑ : G.gammaDerivations U.grading (-n)) :
    ((G.homogeneousMapEquivGammaDerivations d U n).symm ϑ).1 =
      G.gammaDifferentialsLift d U ϑ.1 := by
  obtain ⟨β, rfl⟩ := (G.homogeneousMapEquivGammaDerivations d U n).surjective ϑ
  rw [LinearEquiv.symm_apply_apply]
  refine LinearMap.ext fun (c : G.Variable →₀ A) ↦ ?_
  induction c using Finsupp.induction_linear with
  | zero => exact (β.1.map_zero).trans (LinearMap.map_zero _).symm
  | add c c' hc hc' =>
    exact (β.1.map_add _ _).trans ((congrArg₂ _ hc hc').trans (LinearMap.map_add _ _ _).symm)
  | single j b =>
    refine (congrArg β.1 (G.universalGammaDerivation_generator_smul j b).symm).trans
      ((β.2.2 b _).trans ?_)
    exact (G.gammaDifferentialsLift_single d
      (G.compUniversalGammaDerivation d U n β).1 j b).symm

/-- **Proposition 6.2.3 (4)** [Avr98], the inverse. The homogeneous map $\tilde\vartheta$ attached
to a Γ-derivation `ϑ` of cohomological degree `n` sends $\sum_xa_xdx$, for homogeneous $a_x$, to
$\sum_x(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$.

Source statement: "(4) The map $\beta\mapsto\beta\circ d$ is a natural in $U$ isomorphism
$\mathrm{Hom}_{A\langle X\rangle}(\mathrm{Diff}^\gamma_AA\langle X\rangle,U)\to
\mathrm{Der}^\gamma_A(A\langle X\rangle,U)$ of DG modules over $A\langle X\rangle$, with inverse
given by $\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$."

This is the clause "with inverse given by": the left action is $b\cdot v=(-1)^{|b||v|}v\cdot b$
(`leftSMul`), and the elements $a_xdx$ are read in the coordinates `gammaDifferentialsEquiv`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(4, the inverse), coefficients in degree 0, variables in positive degree"]
theorem homogeneousMapEquivGammaDerivations_symm_apply_sum {n : ℤ}
    (ϑ : G.gammaDerivations U.grading (-n)) (s : Finset G.Variable) (a : G.Variable → A)
    (i : G.Variable → ℕ) (ha : ∀ j ∈ s, a j ∈ 𝒜 (i j)) :
    ((G.homogeneousMapEquivGammaDerivations d U n).symm ϑ).1 ((G.gammaDifferentialsEquiv d).symm
        (∑ j ∈ s, leftSMul 𝒜 G.gammaDifferentialsGrade (a j) (Finsupp.single j 1))) =
      ∑ j ∈ s, (-1 : R) ^ (n.natAbs * i j) •
        leftSMul 𝒜 U.grading (a j) (ϑ.1 (G.generator j)) := by
  rw [homogeneousMapEquivGammaDerivations_symm_val, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h1 := G.single_one_mem_gammaDifferentialsGrade j
  rw [leftSMul_of_mem_of_mem (ha j hj) h1,
    leftSMul_of_mem_of_mem (ha j hj) (ϑ.2.map_mem (G.generator_mem_grade j)), smul_smul, ← pow_add,
    Finsupp.smul_single, op_smul_eq_mul, one_mul, map_smul, map_smul, gammaDifferentialsLift_single]
  congr 1
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul, Int.natAbs_even, Int.even_sub, even_neg, sub_zero,
    Int.even_coe_nat]
  tauto

/-- The action $(b\alpha)(v)=b\,\alpha(v)$ of a homogeneous element `b` of $P\langle X\rangle$, of
homological degree `i`, on the homogeneous maps into a DG module. -/
noncomputable def leftSMulHomogeneousMap
    {L : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)} {n : ℤ}
    {i : ℕ} {b : A} (hb : b ∈ 𝒜 i)
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) L U n) :
    HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) L U (n - i) :=
  ⟨leftSMulLinear 𝒜 U.grading b ∘ₗ β.1, fun k v hv ↦ by
    have h := leftSMul_mem (op_smul_mem_grading U) hb (β.2.1 k v hv)
    rwa [add_sub_assoc] at h, fun a v ↦
      (congrArg _ (β.2.2 a v)).trans (leftSMul_op_smul (op_smul_mem_grading U) b a (β.1 v))⟩

/-- **Proposition 6.2.3 (4)** [Avr98], linearity over $P\langle X\rangle$. The isomorphism
$\beta\mapsto\beta\circ d$ commutes with the action $(b\alpha)(v)=b\,\alpha(v)$ of the homogeneous
elements `b` of $P\langle X\rangle$: $(b\beta)\circ d=b(\beta\circ d)$.

Source statement: "(4) The map $\beta\mapsto\beta\circ d$ is a natural in $U$ isomorphism
$\mathrm{Hom}_{A\langle X\rangle}(\mathrm{Diff}^\gamma_AA\langle X\rangle,U)\to
\mathrm{Der}^\gamma_A(A\langle X\rangle,U)$ of DG modules over $A\langle X\rangle$, with inverse
given by $\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$."

This is the linearity in "isomorphism […] of DG modules over $A\langle X\rangle$". The left action
is $b\cdot v=(-1)^{|b||v|}v\cdot b$ (`leftSMulLinear`); that $b(\beta\circ d)$ is a Γ-derivation is
`IsGammaDerivation.leftSMulLinear_comp`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(4, linearity), coefficients in degree 0, variables in positive degree"]
theorem homogeneousMapEquivGammaDerivations_leftSMul {n : ℤ} {i : ℕ} {b : A} (hb : b ∈ 𝒜 i)
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    (G.homogeneousMapEquivGammaDerivations d U (n - i)
        (leftSMulHomogeneousMap d U hb β)).1 =
      leftSMulLinear 𝒜 U.grading b ∘ₗ (G.homogeneousMapEquivGammaDerivations d U n β).1 :=
  rfl

/-- **Proposition 6.2.3 (4)** [Avr98], compatibility with the differentials. The Γ-derivation
attached to the differential $\partial\circ\beta-(-1)^n\beta\circ\partial$ of a homogeneous map `β`
of degree `n` is $\partial\circ\vartheta-(-1)^n\vartheta\circ\partial$, for `ϑ` the Γ-derivation
attached to `β`.

Source statement: "(4) The map $\beta\mapsto\beta\circ d$ is a natural in $U$ isomorphism
$\mathrm{Hom}_{A\langle X\rangle}(\mathrm{Diff}^\gamma_AA\langle X\rangle,U)\to
\mathrm{Der}^\gamma_A(A\langle X\rangle,U)$ of DG modules over $A\langle X\rangle$, with inverse
given by $\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$."

This is the compatibility with the differentials in "isomorphism […] of DG modules over
$A\langle X\rangle$", for the isomorphism `homogeneousMapEquivGammaDerivations`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3"
  "(4, differentials), coefficients in degree 0, variables in positive degree"]
theorem compUniversalGammaDerivation_homogeneousMapDifferential {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    (G.compUniversalGammaDerivation d U (n + 1) (homogeneousMapDifferential _ β)).1 =
      U.d ∘ₗ (G.compUniversalGammaDerivation d U n β).1 -
        DifferentialGraded.gradedSign R n • ((G.compUniversalGammaDerivation d U n β).1 ∘ₗ d) :=
  LinearMap.ext fun a ↦ congrArg
    (fun v ↦ U.d (β.1 (G.universalGammaDerivation a)) - DifferentialGraded.gradedSign R n • β.1 v)
    (G.gammaDifferentialsEquiv_d_universalGammaDerivation d a)

variable {U}

/-- **Proposition 6.2.3 (4)** [Avr98], naturality in `U`. The Γ-derivation attached to the composite
of a homogeneous map `β` with a homomorphism `φ : U ⟶ V` of DG modules is the composite of `φ` with
the Γ-derivation attached to `β`.

Source statement: "(4) The map $\beta\mapsto\beta\circ d$ is a natural in $U$ isomorphism
$\mathrm{Hom}_{A\langle X\rangle}(\mathrm{Diff}^\gamma_AA\langle X\rangle,U)\to
\mathrm{Der}^\gamma_A(A\langle X\rangle,U)$ of DG modules over $A\langle X\rangle$, with inverse
given by $\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$."

This is the clause "natural in $U$" for the isomorphism `homogeneousMapEquivGammaDerivations`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(4, naturality), coefficients in degree 0, variables in positive degree"]
theorem compUniversalGammaDerivation_compHomogeneousMap
    {V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}
    (φ : Hom U V) {n : ℤ}
    (β : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n) :
    (G.compUniversalGammaDerivation d V n (φ.compHomogeneousMap β)).1 =
      φ.toFun ∘ₗ (G.compUniversalGammaDerivation d U n β).1 :=
  rfl

variable {G} in
/-- A Γ-derivation `κ` into a DG module is the composite of the universal Γ-derivation with the
linear map $\tilde\kappa$ on the Γ-differentials ([Avr98, Proposition 6.2.3 (4)]). -/
theorem IsGammaDerivation.gammaDifferentialsLift_universalGammaDerivation {n : ℤ}
    {κ : A →ₗ[R] U.M} (hκ : G.IsGammaDerivation U.grading (-n) κ) (b : A) :
    G.gammaDifferentialsLift d U κ
      ((G.gammaDifferentialsEquiv d).symm (G.universalGammaDerivation b)) = κ b := by
  have h := (G.isGammaDerivation_comp_universalGammaDerivation d U
    ⟨G.gammaDifferentialsLift d U κ, fun i v hv ↦ G.gammaDifferentialsLift_mem d hκ hv,
      fun a v ↦ G.gammaDifferentialsLift_smul d κ a v⟩).ext_of_generator hκ fun j ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, universalGammaDerivation_generator]
    exact (G.gammaDifferentialsLift_single d κ j 1).trans (one_smul _ _)
  exact LinearMap.congr_fun h b

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
