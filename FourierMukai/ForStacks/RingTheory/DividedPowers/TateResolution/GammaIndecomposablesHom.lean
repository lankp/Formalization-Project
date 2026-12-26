/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GammaIndecomposablesComplex
public import StacksFrontier.Algebra.Module.BalancedTensorProduct

/-!
# Γ-differentials, Γ-indecomposables and homogeneous maps into a complex of `S`-modules

Let `A = P⟨X⟩` be a graded divided power polynomial algebra over a commutative ring `P` with a
differential compatible with the divided powers, `S = H₀(P⟨X⟩)`, `D` the DG module of
Γ-differentials and $\mathrm{Ind}^\gamma_PP\langle X\rangle$ the complex of Γ-indecomposables.  This
file carries out the first half of the proof of [Avr98, Lemma 6.2.6]: the projection
$\pi\colon P\langle X\rangle\to\mathrm{Ind}^\gamma_PP\langle X\rangle$, a chain Γ-derivation, yields
by [Avr98, Proposition 6.2.3 (4)] a morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ with
$dx\mapsto x$; it induces an isomorphism
$S\otimes_{P\langle X\rangle}D\cong\mathrm{Ind}^\gamma_PP\langle X\rangle$, hence isomorphisms
$\mathrm{Hom}_{P\langle X\rangle}(D,V)\cong\mathrm{Hom}_S(\mathrm{Ind}^\gamma_PP\langle X\rangle,V)$
for the complexes `V` of `S`-modules.

## Main definitions

* `…GradedDividedPowerPolynomial.gammaDifferentialsToIndecomposables`: the morphism
  $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$.
* `…GradedDividedPowerPolynomial.augmentationRingHom`: the augmentation $P\langle X\rangle\to S$.
* `…GradedDividedPowerPolynomial.gammaDifferentialsTensorEquiv`: the isomorphism
  $S\otimes_{P\langle X\rangle}D\cong\mathrm{Ind}^\gamma_PP\langle X\rangle$.

## Main results

* `…bijective_precompHomogeneousMap_gammaDifferentialsToIndecomposables`: the isomorphism
  $\mathrm{Hom}_S(\mathrm{Ind}^\gamma_PP\langle X\rangle,V)\cong\mathrm{Hom}_{P\langle
  X\rangle}(D,V)$.
* `…bijective_compGammaIndecomposablesMk`: every Γ-derivation into a complex of `S`-modules is
  $\xi\pi$ for a unique `ξ`.

## Implementation notes

A complex of `S`-modules is a DG module over $P\langle X\rangle$ on which the elements of positive
degree act by zero; then it is a module over $S=P/J$ (`…quotientSMul`), and the `S`-linear maps
between such modules are the $P\langle X\rangle$-linear ones.  As `D` is a right module,
$S\otimes_{P\langle X\rangle}D$ is written $D\otimes_{P\langle X\rangle}S$; it is AxiomMath's tensor
product over a non-commutative ring, `StacksDraft.BalancedTensorProduct` (Stacks 09LL).  The
conventions are those of the module docstring of `GammaDerivation`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Lemma 6.2.6.

## Tags

divided powers, derivation, Γ-differentials, indecomposables
-/

@[expose] public section

universe u v w

open DifferentialGradedModule

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]

/-- **The augmentation** $P\langle X\rangle\to S=P/J$: the class of the component of degree zero. -/
noncomputable def augmentationRingHom : A →+* P ⧸ G.boundaryIdeal d :=
  (Ideal.Quotient.mk (G.boundaryIdeal d)).comp G.coefficientProj

/-- The augmentation maps `a` to the class of its coefficient $\varepsilon(a)$. -/
theorem augmentationRingHom_apply (a : A) :
    G.augmentationRingHom d a = Ideal.Quotient.mk (G.boundaryIdeal d) (G.coefficientProj a) :=
  rfl

/-- The left action of $P\langle X\rangle$ on $S=P/J$ through the augmentation.  An abbreviation, so
that it unfolds when it is declared as an instance. -/
noncomputable abbrev augmentationModule : Module A (P ⧸ G.boundaryIdeal d) :=
  Module.compHom _ (G.augmentationRingHom d)

attribute [local instance] augmentationModule

/-- The left action of $P\langle X\rangle$ on $S$ is the multiplication by the augmentation. -/
theorem smul_eq_augmentationRingHom_mul (a : A) (s : P ⧸ G.boundaryIdeal d) :
    a • s = G.augmentationRingHom d a * s :=
  rfl

section Module

variable {V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}
  (hV : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → ∀ v : V.M, MulOpposite.op a • v = 0)

/-- The action of $S=P/J$ on a DG module over $P\langle X\rangle$ on which the elements of positive
degree act by zero: the class of `p` acts as `p`. -/
noncomputable def quotientSMul (v : V.M) : (P ⧸ G.boundaryIdeal d) →ₗ[R] V.M :=
  Submodule.liftQ ((G.boundaryIdeal d).restrictScalars R)
    (((LinearMap.toSpanSingleton Aᵐᵒᵖ V.M v).restrictScalars R ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap) ∘ₗ ι.toLinearMap) fun _ hp ↦
        G.op_coefficient_smul_eq_zero_of_mem_boundaryIdeal d hV hp v

/-- The class of `p` acts as `p`. -/
theorem quotientSMul_mk (v : V.M) (p : P) :
    G.quotientSMul d hV v (Ideal.Quotient.mk _ p) = MulOpposite.op (ι p) • v :=
  rfl

end Module

variable [IsCompatibleWithDifferential γ d]

/-! ### The morphism from the Γ-differentials to the Γ-indecomposables -/

/-- The morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ of DG modules over $P\langle X\rangle$
attached to the chain Γ-derivation `π` by [Avr98, Proposition 6.2.3 (4)]; it maps `dx` to `x`
([Avr98, proof of Lemma 6.2.6]). -/
noncomputable def gammaDifferentialsToIndecomposables :
    G.gammaDifferentials d ⟶ G.gammaIndecomposables d :=
  have h0 : G.IsGammaDerivation (G.gammaIndecomposables d).grading (-0)
      (G.gammaIndecomposablesMk d) :=
    neg_zero (G := ℤ) ▸ G.isGammaDerivation_gammaIndecomposablesMk d
  let f := (G.homogeneousMapEquivGammaDerivations d (G.gammaIndecomposables d) 0).symm
    ⟨_, mem_gammaDerivations.2 h0⟩
  { toFun := f.1
    map_smul := fun x a ↦ f.2.2 a x
    map_grading := fun n x hx ↦ add_zero n ▸ f.2.1 n x hx
    map_d := by
      have hf : homogeneousMapDifferential _ f = 0 :=
        (G.homogeneousMapDifferential_eq_zero_iff d _ f).2 <| by
          rw [← homogeneousMapEquivGammaDerivations_apply, LinearEquiv.apply_symm_apply]
          exact G.gammaDerivationDifferential_gammaIndecomposablesMk d
      have h := congrArg Subtype.val hf
      rw [homogeneousMapDifferential_val, DifferentialGraded.gradedSign_zero, one_smul] at h
      exact (sub_eq_zero.1 h).symm }

/-- The morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ composed with the universal
Γ-derivation is the projection `π`. -/
theorem gammaDifferentialsToIndecomposables_universalGammaDerivation (b : A) :
    (G.gammaDifferentialsToIndecomposables d).toFun
        ((G.gammaDifferentialsEquiv d).symm (G.universalGammaDerivation b)) =
      G.gammaIndecomposablesMk d b := by
  have h0 : G.IsGammaDerivation (G.gammaIndecomposables d).grading (-0)
      (G.gammaIndecomposablesMk d) := by
    rw [neg_zero]
    exact G.isGammaDerivation_gammaIndecomposablesMk d
  exact (LinearMap.congr_fun (G.homogeneousMapEquivGammaDerivations_symm_val d _
    ⟨_, mem_gammaDerivations.2 h0⟩) _).trans
      (h0.gammaDifferentialsLift_universalGammaDerivation d b)

/-- The morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ maps `dx` to the class of `x`: it maps
the basis `dX` of `D` onto the basis `X` of $\mathrm{Ind}^\gamma_PP\langle X\rangle$
([Avr98, proof of Lemma 6.2.6]). -/
theorem gammaDifferentialsToIndecomposables_generator (j : G.Variable) :
    (G.gammaDifferentialsToIndecomposables d).toFun
        ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1)) =
      G.gammaIndecomposablesMk d (G.generator j) := by
  rw [← universalGammaDerivation_generator,
    gammaDifferentialsToIndecomposables_universalGammaDerivation]

/-- The morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ in coordinates: it maps
$\sum_xdx\cdot c_x$ to $\sum_x\bar c_x\,x$, for $\bar c_x$ the class of $c_x$ in `S = P/J`. -/
theorem gammaIndecomposablesEquiv_gammaDifferentialsToIndecomposables
    (v : (G.gammaDifferentials d).M) (j : G.Variable) :
    G.gammaIndecomposablesEquiv d ((G.gammaDifferentialsToIndecomposables d).toFun v) j =
      Ideal.Quotient.mk (G.boundaryIdeal d)
        (G.coefficientProj (G.gammaDifferentialsEquiv d v j)) := by
  classical
  obtain ⟨c, rfl⟩ := (G.gammaDifferentialsEquiv d).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add c c' hc hc' => simp only [map_add, Finsupp.add_apply, hc, hc']
  | single i b =>
    have h : (G.gammaDifferentialsEquiv d).symm (Finsupp.single i b) =
        MulOpposite.op b • (G.gammaDifferentialsEquiv d).symm (Finsupp.single i 1) := by
      rw [LinearEquiv.symm_apply_eq, gammaDifferentialsEquiv_smul, LinearEquiv.apply_symm_apply,
        Finsupp.smul_single, op_smul_eq_mul, one_mul]
    have hq : (G.gammaDifferentialsToIndecomposables d).toFun
        ((G.gammaDifferentialsEquiv d).symm (Finsupp.single i b)) =
          MulOpposite.op b • G.gammaIndecomposablesMk d (G.generator i) := by
      rw [h, ← gammaDifferentialsToIndecomposables_generator]
      exact (G.gammaDifferentialsToIndecomposables d).map_smul _ b
    rw [hq]
    refine (DFunLike.congr_fun (G.gammaIndecomposablesEquiv_op_smul d b _) j).trans ?_
    rw [gammaIndecomposablesEquiv_mk_generator, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs
    · rw [smul_eq_mul, mul_one]
    · rw [smul_zero, map_zero, map_zero]

/-- The morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ is surjective. -/
theorem gammaDifferentialsToIndecomposables_surjective :
    Function.Surjective (G.gammaDifferentialsToIndecomposables d).toFun := fun v ↦ by
  obtain ⟨b, rfl⟩ := G.gammaIndecomposablesMk_surjective d v
  exact ⟨_, G.gammaDifferentialsToIndecomposables_universalGammaDerivation d b⟩

/-! ### The isomorphism of `S ⊗ D` with the Γ-indecomposables -/

/-- The tensor product $S\otimes_{P\langle X\rangle}D$ of the augmentation module `S` and the module
`D` of Γ-differentials, written with the right module `D` on the left.  An abbreviation, so that the
module structure of the balanced tensor product applies. -/
abbrev GammaDifferentialsTensor : Type (max v w) :=
  StacksDraft.BalancedTensorProduct R A (G.gammaDifferentials d).M (P ⧸ G.boundaryIdeal d)

/-- The coordinates of the morphism $S\otimes_{P\langle X\rangle}D\to\mathrm{Ind}^\gamma_PP\langle
X\rangle$ induced by $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$: it maps $s\otimes v$ to `s` times
the family of the coordinates of the image of `v` in the basis `X`. -/
noncomputable def gammaDifferentialsTensorCoeffs :
    G.GammaDifferentialsTensor d →ₗ[R] (G.Variable →₀ P ⧸ G.boundaryIdeal d) :=
  StacksDraft.BalancedTensorProduct.lift
    (LinearMap.mk₂ R (fun v s ↦ s • G.gammaIndecomposablesEquiv d
        ((G.gammaDifferentialsToIndecomposables d).toFun v))
      (fun v w s ↦ by rw [map_add, map_add, smul_add])
      (fun r v s ↦ by rw [map_smul, map_smul, smul_comm])
      (fun v s t ↦ add_smul _ _ _) fun r v s ↦ smul_assoc _ _ _)
    fun v a s ↦ by
      have h : (G.gammaDifferentialsToIndecomposables d).toFun (MulOpposite.op a • v) =
          MulOpposite.op a • (G.gammaDifferentialsToIndecomposables d).toFun v :=
        (G.gammaDifferentialsToIndecomposables d).map_smul v a
      rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, h, gammaIndecomposablesEquiv_op_smul,
        smul_eq_augmentationRingHom_mul, augmentationRingHom_apply, mul_comm, mul_smul]

/-- The coordinates of the image of $s\otimes v$ are `s` times those of the image of `v`. -/
theorem gammaDifferentialsTensorCoeffs_tmul (v : (G.gammaDifferentials d).M)
    (s : P ⧸ G.boundaryIdeal d) :
    G.gammaDifferentialsTensorCoeffs d (StacksDraft.BalancedTensorProduct.tmul R A _ _ v s) =
      s • G.gammaIndecomposablesEquiv d ((G.gammaDifferentialsToIndecomposables d).toFun v) :=
  rfl

/-- The morphism $S\otimes_{P\langle X\rangle}D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ maps
$s\otimes dx$ to $s\,x$; in particular it maps the basis of the $1\otimes dx$ onto the basis
`X`. -/
theorem gammaDifferentialsTensorCoeffs_tmul_single (j : G.Variable)
    (s : P ⧸ G.boundaryIdeal d) :
    G.gammaDifferentialsTensorCoeffs d (StacksDraft.BalancedTensorProduct.tmul R A _ _
      ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1)) s) = Finsupp.single j s := by
  rw [gammaDifferentialsTensorCoeffs_tmul, gammaDifferentialsToIndecomposables_generator,
    gammaIndecomposablesEquiv_mk_generator, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- For $v=\sum_xdx\cdot c_x$ in `D` and $s\in S$, the element $s\otimes v$ of
$S\otimes_{P\langle X\rangle}D$ is $\sum_xc_xs\otimes dx$. -/
theorem tmul_eq_sum (v : (G.gammaDifferentials d).M) (s : P ⧸ G.boundaryIdeal d) :
    StacksDraft.BalancedTensorProduct.tmul R A _ _ v s =
      (G.gammaDifferentialsEquiv d v).sum fun j a ↦ StacksDraft.BalancedTensorProduct.tmul R A _ _
        ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1)) (a • s) := by
  have hv : v = (G.gammaDifferentialsEquiv d v).sum fun j a ↦
      MulOpposite.op a • (G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1) := by
    refine (G.gammaDifferentialsEquiv d).injective ?_
    rw [Finsupp.sum, map_sum]
    conv_lhs => rw [← Finsupp.sum_single (G.gammaDifferentialsEquiv d v)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gammaDifferentialsEquiv_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_single,
      op_smul_eq_mul, one_mul]
  conv_lhs => rw [hv]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ StacksDraft.BalancedTensorProduct.tmul_balanced R A _ _ _ _ _

/-- The morphism of free `S`-modules with bases $1\otimes dx$ and `X`, the inverse of
`gammaDifferentialsTensorCoeffs`: it maps `x` to $1\otimes dx$. -/
noncomputable def gammaDifferentialsTensorOfCoeffs :
    (G.Variable →₀ P ⧸ G.boundaryIdeal d) →ₗ[R] G.GammaDifferentialsTensor d :=
  Finsupp.lsum R fun j ↦ StacksDraft.BalancedTensorProduct.tmul R A _ _
    ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1))

/-- The morphism maps $s\,x$ to $s\otimes dx$. -/
theorem gammaDifferentialsTensorOfCoeffs_single (j : G.Variable) (s : P ⧸ G.boundaryIdeal d) :
    G.gammaDifferentialsTensorOfCoeffs d (Finsupp.single j s) =
      StacksDraft.BalancedTensorProduct.tmul R A _ _
        ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1)) s :=
  Finsupp.lsum_single _ _ _ _

/-- The morphism $S\otimes_{P\langle X\rangle}D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ is
bijective, as it is bijective on the bases. -/
theorem bijective_gammaDifferentialsTensorCoeffs :
    Function.Bijective (G.gammaDifferentialsTensorCoeffs d) := by
  have h₁ : (G.gammaDifferentialsTensorCoeffs d).comp (G.gammaDifferentialsTensorOfCoeffs d) =
      LinearMap.id := Finsupp.lhom_ext fun j s ↦ by
    rw [LinearMap.comp_apply, gammaDifferentialsTensorOfCoeffs_single,
      gammaDifferentialsTensorCoeffs_tmul_single, LinearMap.id_apply]
  have h₂ : (G.gammaDifferentialsTensorOfCoeffs d).comp (G.gammaDifferentialsTensorCoeffs d) =
      LinearMap.id := StacksDraft.BalancedTensorProduct.hom_ext R A _ _ _ _ fun v s ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply, tmul_eq_sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gammaDifferentialsTensorCoeffs_tmul_single, gammaDifferentialsTensorOfCoeffs_single]
  exact Function.bijective_iff_has_inverse.2
    ⟨G.gammaDifferentialsTensorOfCoeffs d, LinearMap.congr_fun h₂, LinearMap.congr_fun h₁⟩

/-- **The isomorphism $S\otimes_{P\langle X\rangle}D\cong\mathrm{Ind}^\gamma_PP\langle X\rangle$**
([Avr98, proof of Lemma 6.2.6]: the morphism $D\to\mathrm{Ind}^\gamma_AA\langle X\rangle$ "induces a
morphism of complexes of free $S$–modules
$S\otimes_{A\langle X\rangle}D\to\mathrm{Ind}^\gamma_AA\langle X\rangle$ that is bijective on the
bases, and hence is an isomorphism").  It is stated as an `R`-linear isomorphism; that it is induced
by $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ is `gammaDifferentialsTensorEquiv_tmul_one`. -/
noncomputable def gammaDifferentialsTensorEquiv :
    G.GammaDifferentialsTensor d ≃ₗ[R] (G.gammaIndecomposables d).M :=
  LinearEquiv.trans (M₂ := G.Variable →₀ P ⧸ G.boundaryIdeal d)
    (LinearEquiv.ofBijective _ (G.bijective_gammaDifferentialsTensorCoeffs d))
    (G.gammaIndecomposablesEquiv d).symm

/-- The isomorphism $S\otimes_{P\langle X\rangle}D\cong\mathrm{Ind}^\gamma_PP\langle X\rangle$ is
induced by the morphism $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$. -/
theorem gammaDifferentialsTensorEquiv_tmul_one (v : (G.gammaDifferentials d).M) :
    G.gammaDifferentialsTensorEquiv d (StacksDraft.BalancedTensorProduct.tmul R A _ _ v 1) =
      (G.gammaDifferentialsToIndecomposables d).toFun v := by
  refine (congrArg (G.gammaIndecomposablesEquiv d).symm
    (G.gammaDifferentialsTensorCoeffs_tmul d v 1)).trans ?_
  rw [one_smul, LinearEquiv.symm_apply_apply]

/-! ### Homogeneous maps into a complex of `S`-modules -/

section Module

variable {V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}
  (hV : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → ∀ v : V.M, MulOpposite.op a • v = 0)

/-- The map $S\otimes_{P\langle X\rangle}D\to V$, $s\otimes v\mapsto s\,\beta(v)$, attached to a
$P\langle X\rangle$-linear map $\beta\colon D\to V$ into a complex of `S`-modules: the value at `β`
of the isomorphism
$\mathrm{Hom}_{P\langle X\rangle}(D,V)\cong\mathrm{Hom}_S(S\otimes_{P\langle X\rangle}D,V)$ of
[Avr98, proof of Lemma 6.2.6]. -/
noncomputable def gammaDifferentialsTensorLift (β : (G.gammaDifferentials d).M →ₗ[R] V.M)
    (hβ : ∀ v (a : A), β (MulOpposite.op a • v) = MulOpposite.op a • β v) :
    G.GammaDifferentialsTensor d →ₗ[R] V.M :=
  StacksDraft.BalancedTensorProduct.lift
    (LinearMap.mk₂ R (fun v s ↦ G.quotientSMul d hV (β v) s)
      (fun v w s ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
        simp only [quotientSMul_mk, map_add, smul_add])
      (fun r v s ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
        simp only [quotientSMul_mk, map_smul, smul_comm r])
      (fun _ s t ↦ map_add _ s t) fun r _ s ↦ map_smul _ r s)
    fun v a s ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, smul_eq_augmentationRingHom_mul,
        augmentationRingHom_apply, ← map_mul, quotientSMul_mk, quotientSMul_mk, hβ,
        G.op_smul_eq_op_coefficient_coefficientProj_smul d hV a, smul_smul, map_mul,
        MulOpposite.op_mul]

/-- The map attached to `β` sends $1\otimes v$ to $\beta(v)$. -/
theorem gammaDifferentialsTensorLift_tmul_one (β : (G.gammaDifferentials d).M →ₗ[R] V.M)
    (hβ : ∀ v (a : A), β (MulOpposite.op a • v) = MulOpposite.op a • β v)
    (v : (G.gammaDifferentials d).M) :
    G.gammaDifferentialsTensorLift d hV β hβ
      (StacksDraft.BalancedTensorProduct.tmul R A _ _ v 1) = β v := by
  have h : G.gammaDifferentialsTensorLift d hV β hβ
      (StacksDraft.BalancedTensorProduct.tmul R A _ _ v 1) =
        G.quotientSMul d hV (β v) (Ideal.Quotient.mk _ 1) := rfl
  rw [h, quotientSMul_mk, map_one, MulOpposite.op_one, one_smul]

include hV

/-- **The isomorphism $\mathrm{Hom}_S(\mathrm{Ind}^\gamma_PP\langle
X\rangle,V)\cong\mathrm{Hom}_{P\langle X\rangle}(D,V)$** for a complex `V` of `S`-modules ([Avr98,
proof of Lemma 6.2.6]): the composition with $D\to\mathrm{Ind}^\gamma_PP\langle X\rangle$ is
bijective on the homogeneous maps of each degree.  It is compatible with the differentials by
`DifferentialGradedModule.Hom.homogeneousMapDifferential_precompHomogeneousMap`. -/
theorem bijective_precompHomogeneousMap_gammaDifferentialsToIndecomposables (n : ℤ) :
    Function.Bijective fun ξ : HomogeneousMap _ (G.gammaIndecomposables d) V n ↦
      (G.gammaDifferentialsToIndecomposables d).precompHomogeneousMap ξ := by
  have hsurj := G.gammaDifferentialsToIndecomposables_surjective d
  refine ⟨fun ξ ξ' h ↦ Subtype.ext (LinearMap.ext fun v ↦ ?_), fun β ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hsurj v
    exact LinearMap.congr_fun (congrArg Subtype.val h) w
  · have hβ (v : (G.gammaDifferentials d).M) (a : A) :
        β.1 (MulOpposite.op a • v) = MulOpposite.op a • β.1 v := β.2.2 a v
    let ξ : (G.gammaIndecomposables d).M →ₗ[R] V.M :=
      G.gammaDifferentialsTensorLift d hV β.1 hβ ∘ₗ
        (G.gammaDifferentialsTensorEquiv d).symm.toLinearMap
    have hξ (v : (G.gammaDifferentials d).M) :
        ξ ((G.gammaDifferentialsToIndecomposables d).toFun v) = β.1 v := by
      rw [← gammaDifferentialsTensorEquiv_tmul_one, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, gammaDifferentialsTensorLift_tmul_one]
    refine ⟨⟨ξ, ?_, fun a w ↦ ?_⟩, Subtype.ext (LinearMap.ext hξ)⟩
    swap
    · obtain ⟨v, rfl⟩ := hsurj w
      exact (congrArg ξ ((G.gammaDifferentialsToIndecomposables d).map_smul v a).symm).trans
        ((hξ _).trans ((hβ v a).trans (congrArg _ (hξ v).symm)))
    rintro i _ ⟨b, hb, rfl⟩
    have h := β.2.1 i _ (G.universalGammaDerivation_mem hb)
    refine (congrArg (· ∈ V.grading (i + n)) ?_).mpr h
    exact (congrArg ξ
      (G.gammaDifferentialsToIndecomposables_universalGammaDerivation d b).symm).trans (hξ _)

end Module

/-! ### Γ-derivations into a complex of `S`-modules -/

section Derivation

variable (V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d))

/-- The map $\xi\mapsto\xi\pi$ from the homogeneous maps
$\mathrm{Ind}^\gamma_PP\langle X\rangle\to V$ of cohomological degree `n` to the Γ-derivations
$P\langle X\rangle\to V$ of homological degree `-n`, for the projection `π` onto the
Γ-indecomposables. -/
noncomputable def compGammaIndecomposablesMk (n : ℤ)
    (ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n) :
    G.gammaDerivations V.grading (-n) :=
  G.homogeneousMapEquivGammaDerivations d V n
    ((G.gammaDifferentialsToIndecomposables d).precompHomogeneousMap ξ)

/-- The Γ-derivation attached to `ξ` is $\xi\pi$. -/
theorem compGammaIndecomposablesMk_val {n : ℤ}
    (ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n) :
    (G.compGammaIndecomposablesMk d V n ξ).1 = ξ.1 ∘ₗ G.gammaIndecomposablesMk d :=
  LinearMap.ext fun b ↦ congrArg ξ.1
    (G.gammaDifferentialsToIndecomposables_universalGammaDerivation d b)

/-- The map $\xi\mapsto\xi\pi$ is compatible with the differentials. -/
theorem gammaDerivationDifferential_compGammaIndecomposablesMk {n : ℤ}
    (ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n) :
    gammaDerivationDifferential d V n (G.compGammaIndecomposablesMk d V n ξ).1 =
      (G.compGammaIndecomposablesMk d V (n + 1) (homogeneousMapDifferential _ ξ)).1 := by
  rw [compGammaIndecomposablesMk, compGammaIndecomposablesMk,
    ← Hom.homogeneousMapDifferential_precompHomogeneousMap]
  exact (G.compUniversalGammaDerivation_homogeneousMapDifferential_eq d V _).symm

variable {V}

/-- The isomorphism $\mathrm{Hom}_S(\mathrm{Ind}^\gamma_PP\langle X\rangle,V)\cong
\mathrm{Der}^\gamma_P(P\langle X\rangle,V)$, $\xi\mapsto\xi\pi$, for a complex `V` of `S`-modules
([Avr98, proof of Lemma 6.2.6]): the composite of $\mathrm{Hom}_S(\mathrm{Ind}^\gamma_PP\langle
X\rangle,V)\cong\mathrm{Hom}_{P\langle X\rangle}(D,V)$ with the isomorphism of [Avr98, Proposition
6.2.3 (4)]. -/
theorem bijective_compGammaIndecomposablesMk
    (hV : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → ∀ v : V.M, MulOpposite.op a • v = 0) (n : ℤ) :
    Function.Bijective (G.compGammaIndecomposablesMk d V n) :=
  (G.homogeneousMapEquivGammaDerivations d V n).bijective.comp
    (G.bijective_precompHomogeneousMap_gammaDifferentialsToIndecomposables d hV n)

/-- For a complex `V` of `S`-modules, the chain maps `ξ` on the complex of Γ-indecomposables with
values in `V` correspond to the chain Γ-derivations $\xi\pi$. -/
theorem homogeneousMapDifferential_eq_zero_iff_compGammaIndecomposablesMk
    (hV : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → ∀ v : V.M, MulOpposite.op a • v = 0) {n : ℤ}
    (ξ : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaIndecomposables d) V n) :
    homogeneousMapDifferential _ ξ = 0 ↔
      gammaDerivationDifferential d V n
        (G.compGammaIndecomposablesMk d V n ξ).1 = 0 := by
  have h0 : (G.compGammaIndecomposablesMk d V (n + 1) 0).1 = 0 := by
    rw [compGammaIndecomposablesMk_val]
    exact LinearMap.zero_comp _
  rw [gammaDerivationDifferential_compGammaIndecomposablesMk,
    ← (G.bijective_compGammaIndecomposablesMk d hV (n + 1)).1.eq_iff, Subtype.ext_iff, h0]

end Derivation

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
