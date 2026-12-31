/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DerivedCategories.OrthogonalResolutions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyPResolution
public import Preliminaries.DifferentialGradedAlgebra.Module.Restriction
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategory
public import Preliminaries.DifferentialGradedAlgebra.SemiFree
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationCommutator
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationExistence
public import Preliminaries.Tags.Attribute

/-!
# The DG module of Γ-differentials

For a graded divided power polynomial algebra $P\langle X\rangle$ (AxiomMath's
`DividedPowers.TateResolution.GradedDividedPowerPolynomial`) with a differential `∂` compatible
with the divided powers, this file constructs the DG module
$\mathrm{Diff}^\gamma_PP\langle X\rangle$ of Γ-differentials and the universal Γ-derivation
$d\colon P\langle X\rangle\to\mathrm{Diff}^\gamma_PP\langle X\rangle$ of
[Avr98, Proposition 6.2.3]: the module `D` is free on symbols `dx`,
the derivation `d` is the Γ-derivation with $d(x)=dx$ of [Avr98, Remark 6.2.2], the differential
of `D` is defined by formula (3), and $\partial\circ d-d\circ\partial$ is a Γ-derivation
vanishing on the variables, hence zero, which gives $\partial^2=0$.

## Main definitions

* `…GradedDividedPowerPolynomial.gammaDifferentialsGrade`: the grading of the free right module
  `G.Variable →₀ A` on the symbols `dx`, `|dx| = |x|`.
* `…GradedDividedPowerPolynomial.universalGammaDerivation`: the Γ-derivation `d` with `x ↦ dx`.
* `…GradedDividedPowerPolynomial.gammaDifferentialsDifferential`: the differential of `D`.
* `…GradedDividedPowerPolynomial.gammaDifferentials`: the DG module of Γ-differentials, with its
  coordinates `…gammaDifferentialsEquiv`.

## Main results

* `…isGammaDerivation_universalGammaDerivation`, `…universalGammaDerivation_generator`: `d` is a
  Γ-derivation of degree zero with $d(x)=dx$.
* `…gammaDifferentialsEquiv_d_universalGammaDerivation`: `d` is a chain map.
* `…gammaDifferentialsEquiv_d_single`, `…gammaDifferentialsEquiv_d_leftSMul`: formula (3), with
  the right action and as printed.
* `…bijective_basisSum_gammaDifferentials`, `…isSemiFree_gammaDifferentials`: the symbols `dx`
  form a basis of the DG module of Γ-differentials, which is semi-free.

## Implementation notes

The conventions are those of the module docstring of `GammaDerivation`: modules are right
modules, `v ⋆ a` is `MulOpposite.op a • v`, and the homological degree `m` is the cohomological
degree `-m`. The underlying module is the type `G.Variable →₀ A` of finitely supported families
$(c_x)_x$, read as $\sum_xdx\cdot c_x$, so that `dx = Finsupp.single x 1`; the statements on the
bundled DG module are transported along the identity `gammaDifferentialsEquiv`. Formula (3)
reads $\partial(dx\cdot b)=d(\partial x)\cdot b+(-1)^{|x|}dx\cdot\partial b$ with the right
action.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 6.2.3.

## Tags

divided powers, derivation, Γ-differentials, Tate resolution, semi-free
-/

@[expose] public section

universe u v w

open DirectSum

namespace DividedPowers.TateResolution

@[inherit_doc MulOpposite.op]
local notation:73 v:73 " ⋆ " a:74 => MulOpposite.op a • v

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

/-! ### The graded module `D` with basis `dX` -/

/-- The grading of the free right module `D` on symbols `dx`, `|dx| = |x|`, over `A = P⟨X⟩`: an
element $\sum_x dx\cdot c_x$ has cohomological degree `k` when every coefficient $c_x$ has
cohomological degree $k+|x|$. -/
def gammaDifferentialsGrade (G : GradedDividedPowerPolynomial 𝒜 γ ι) (k : ℤ) :
    Submodule R (G.Variable →₀ A) where
  carrier := {c | ∀ j, c j ∈ cohomologicalGrade 𝒜 (k + G.varDegree j)}
  add_mem' hc hc' j := add_mem (hc j) (hc' j)
  zero_mem' _ := zero_mem _
  smul_mem' r _ hc j := Submodule.smul_mem _ r (hc j)

/-- An element of `D` has cohomological degree `k` when its coefficient at `dx` has cohomological
degree $k+|x|$ for every variable `x`. -/
theorem mem_gammaDifferentialsGrade (G : GradedDividedPowerPolynomial 𝒜 γ ι) {k : ℤ}
    {c : G.Variable →₀ A} :
    c ∈ G.gammaDifferentialsGrade k ↔ ∀ j, c j ∈ cohomologicalGrade 𝒜 (k + G.varDegree j) :=
  Iff.rfl

/-- The element $dx\cdot b$ has cohomological degree `k` when `b` has cohomological degree
$k+|x|$. -/
theorem single_mem_gammaDifferentialsGrade (G : GradedDividedPowerPolynomial 𝒜 γ ι) {k : ℤ}
    (j : G.Variable) {b : A} (hb : b ∈ cohomologicalGrade 𝒜 (k + G.varDegree j)) :
    Finsupp.single j b ∈ G.gammaDifferentialsGrade k := by
  classical
  intro j'
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hb
  · exact zero_mem _

/-- The right action of an element of cohomological degree `q` raises the cohomological degree
of `D` by `q`. -/
theorem op_smul_mem_gammaDifferentialsGrade (G : GradedDividedPowerPolynomial 𝒜 γ ι) {p q : ℤ}
    {c : G.Variable →₀ A} {a : A} (hc : c ∈ G.gammaDifferentialsGrade p)
    (ha : a ∈ cohomologicalGrade 𝒜 q) : MulOpposite.op a • c ∈ G.gammaDifferentialsGrade (p + q) :=
  fun j ↦ by
    rw [Finsupp.smul_apply, op_smul_eq_mul, add_right_comm]
    exact SetLike.mul_mem_graded (hc j) ha

/-- The module `D` is a graded right module: the right action of an element of homological
degree `i` lowers the cohomological degree by `i`. -/
theorem op_smul_mem_gammaDifferentialsGrade_of_mem (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    (p : ℤ) (i : ℕ) (c : G.Variable →₀ A) (a : A) (hc : c ∈ G.gammaDifferentialsGrade p)
    (ha : a ∈ 𝒜 i) : MulOpposite.op a • c ∈ G.gammaDifferentialsGrade (p - i) :=
  G.op_smul_mem_gammaDifferentialsGrade hc
    (show a ∈ cohomologicalGrade 𝒜 (-(i : ℤ)) by rwa [cohomologicalGrade_neg_natCast])

/-- The symbol `dx` has the homological degree of `x`. -/
theorem single_one_mem_gammaDifferentialsGrade (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    (j : G.Variable) :
    Finsupp.single j (1 : A) ∈ G.gammaDifferentialsGrade (-(G.varDegree j : ℤ) - 0) :=
  G.single_mem_gammaDifferentialsGrade j (by
    rw [sub_zero, neg_add_cancel, cohomologicalGrade_zero]
    exact SetLike.one_mem_graded 𝒜)

/-! ### The decomposition of `D` into its homogeneous pieces -/

/-- The element $dx\cdot b$, for `b` of cohomological degree `q`, as an element of the piece of
`D` of cohomological degree $q-|x|$. -/
noncomputable def gammaDifferentialsSingle (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    (j : G.Variable) (q : ℤ) :
    cohomologicalGrade 𝒜 q →+ G.gammaDifferentialsGrade (q - G.varDegree j) where
  toFun b := ⟨Finsupp.single j (b : A),
    G.single_mem_gammaDifferentialsGrade j (by rw [sub_add_cancel]; exact b.2)⟩
  map_zero' := Subtype.ext (Finsupp.single_zero j)
  map_add' _ _ := Subtype.ext (Finsupp.single_add j _ _)

/-- The decomposition of an element of `D` into its homogeneous components: the component of
degree `k` of $\sum_xdx\cdot c_x$ is $\sum_xdx\cdot c_x'$ with $c_x'$ the component of degree
$k+|x|$ of $c_x$. -/
noncomputable def gammaDifferentialsDecompose (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    (G.Variable →₀ A) →+ ⨁ k, G.gammaDifferentialsGrade k :=
  Finsupp.liftAddHom fun j ↦
    (DirectSum.toAddMonoid fun q : ℤ ↦
      (DirectSum.of (fun k ↦ G.gammaDifferentialsGrade k) (q - G.varDegree j)).comp
        (G.gammaDifferentialsSingle j q)).comp
      (DirectSum.decomposeAddEquiv (cohomologicalGrade 𝒜)).toAddMonoidHom

/-- The decomposition of $dx\cdot b$, for `b` of cohomological degree `q`, is concentrated in
degree $q-|x|$. -/
theorem gammaDifferentialsDecompose_single (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    (j : G.Variable) {q : ℤ} {b : A} (hb : b ∈ cohomologicalGrade 𝒜 q) :
    G.gammaDifferentialsDecompose (Finsupp.single j b) =
      DirectSum.of (fun k ↦ G.gammaDifferentialsGrade k) (q - G.varDegree j)
        (G.gammaDifferentialsSingle j q ⟨b, hb⟩) := by
  rw [gammaDifferentialsDecompose, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
  change DirectSum.toAddMonoid _ (DirectSum.decompose (cohomologicalGrade 𝒜) b) = _
  rw [DirectSum.decompose_of_mem _ hb]
  exact DirectSum.toAddMonoid_of _ _ _

/-- The sum of the homogeneous components of an element of `D` is the element. -/
theorem coeAddMonoidHom_comp_gammaDifferentialsDecompose
    (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    (DirectSum.coeAddMonoidHom G.gammaDifferentialsGrade).comp G.gammaDifferentialsDecompose =
      AddMonoidHom.id _ := by
  refine Finsupp.addHom_ext fun j b ↦ ?_
  induction b using DirectSum.Decomposition.inductionOn (cohomologicalGrade 𝒜) with
  | zero => simp
  | @homogeneous q b =>
    rw [AddMonoidHom.comp_apply, G.gammaDifferentialsDecompose_single j b.2,
      DirectSum.coeAddMonoidHom_of]
    rfl
  | add b b' hb hb' => rw [Finsupp.single_add, map_add, hb, hb', map_add]

/-- The decomposition of a homogeneous element of `D` is concentrated in its degree. -/
theorem gammaDifferentialsDecompose_comp_coeAddMonoidHom
    (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    G.gammaDifferentialsDecompose.comp (DirectSum.coeAddMonoidHom G.gammaDifferentialsGrade) =
      AddMonoidHom.id _ := by
  refine DirectSum.addHom_ext fun k c ↦ ?_
  have hof : ∀ (j : G.Variable) {k' : ℤ} (hk : k' = k)
      (hc' : Finsupp.single j ((c : G.Variable →₀ A) j) ∈ G.gammaDifferentialsGrade k'),
      DirectSum.of (fun k ↦ G.gammaDifferentialsGrade k) k' ⟨_, hc'⟩ =
        DirectSum.of (fun k ↦ G.gammaDifferentialsGrade k) k
          ⟨Finsupp.single j ((c : G.Variable →₀ A) j), hk ▸ hc'⟩ := by
    intro j k' hk hc'
    subst hk
    rfl
  rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
  conv_lhs => rw [← Finsupp.sum_single (c : G.Variable →₀ A), Finsupp.sum, map_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ (G.gammaDifferentialsDecompose_single j (c.2 j)).trans
    (hof j (add_sub_cancel_right k _) _), ← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finsupp.sum_single (c : G.Variable →₀ A)

/-- The module `D` is the direct sum of its homogeneous pieces. -/
noncomputable instance instDecompositionGammaDifferentialsGrade
    (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    DirectSum.Decomposition G.gammaDifferentialsGrade :=
  DirectSum.Decomposition.ofAddHom G.gammaDifferentialsGrade G.gammaDifferentialsDecompose
    G.coeAddMonoidHom_comp_gammaDifferentialsDecompose
    G.gammaDifferentialsDecompose_comp_coeAddMonoidHom

/-! ### The universal Γ-derivation -/

/-- The universal Γ-derivation `P⟨X⟩ → D`, of degree zero, with `x ↦ dx`
([Avr98, proof of Proposition 6.2.3]: "By Remark 6.2.2, there is a unique degree zero
Γ-derivation $d\colon A\langle X\rangle\to D$, such that $d(x)=dx$ for all $x\in X$"). -/
noncomputable def universalGammaDerivation (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    A →ₗ[R] (G.Variable →₀ A) :=
  (G.existsUnique_isGammaDerivation G.gammaDifferentialsGrade
    G.op_smul_mem_gammaDifferentialsGrade_of_mem 0 (fun j ↦ Finsupp.single j 1)
    G.single_one_mem_gammaDifferentialsGrade).exists.choose

/-- **Proposition 6.2.3** [Avr98], the universal Γ-derivation. The map `universalGammaDerivation` is
a Γ-derivation of degree zero.

Source statement: "There exist a semi-free DG module $\mathrm{Diff}^\gamma_AA\langle X\rangle$ over
$A\langle X\rangle$ and a degree zero chain Γ-derivation $d\colon A\langle
X\rangle\to\mathrm{Diff}^\gamma_AA\langle X\rangle$ such that […]": the clause "a degree zero […]
Γ-derivation". That it is a chain map is `gammaDifferentialsEquiv_d_universalGammaDerivation`.

The conventions (right modules, cohomological degrees, a Γ-derivation of homological degree `-n`
having cohomological degree `n`) are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3"
  "(degree zero Γ-derivation), coefficients in degree 0, variables in positive degree"]
theorem isGammaDerivation_universalGammaDerivation (G : GradedDividedPowerPolynomial 𝒜 γ ι) :
    G.IsGammaDerivation G.gammaDifferentialsGrade 0 G.universalGammaDerivation :=
  (G.existsUnique_isGammaDerivation G.gammaDifferentialsGrade
    G.op_smul_mem_gammaDifferentialsGrade_of_mem 0 (fun j ↦ Finsupp.single j 1)
    G.single_one_mem_gammaDifferentialsGrade).exists.choose_spec.1

/-- **Proposition 6.2.3 (2)** [Avr98]. The universal Γ-derivation sends a variable `x` to `dx`.

Source statement: "(2) $d(x)=dx$ for all $x\in X$."

The symbol `dx` is the element `Finsupp.single x 1` of the free right module `G.Variable →₀ A`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(2), coefficients in degree 0, variables in positive degree", simp]
theorem universalGammaDerivation_generator (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    (j : G.Variable) : G.universalGammaDerivation (G.generator j) = Finsupp.single j 1 :=
  (G.existsUnique_isGammaDerivation G.gammaDifferentialsGrade
    G.op_smul_mem_gammaDifferentialsGrade_of_mem 0 (fun j ↦ Finsupp.single j 1)
    G.single_one_mem_gammaDifferentialsGrade).exists.choose_spec.2 j

/-- The universal Γ-derivation preserves cohomological degrees. -/
theorem universalGammaDerivation_mem (G : GradedDividedPowerPolynomial 𝒜 γ ι) {q : ℤ} {a : A}
    (ha : a ∈ cohomologicalGrade 𝒜 q) :
    G.universalGammaDerivation a ∈ G.gammaDifferentialsGrade q := by
  have h := G.isGammaDerivation_universalGammaDerivation.map_mem_cohomologicalGrade ha
  rwa [sub_zero] at h

/-- The element $dx\cdot b$ is the function with the value `b` at `x` and `0` at the other
variables. -/
theorem universalGammaDerivation_generator_smul (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    (j : G.Variable) (b : A) :
    G.universalGammaDerivation (G.generator j) ⋆ b = Finsupp.single j b := by
  rw [universalGammaDerivation_generator, Finsupp.smul_single, op_smul_eq_mul, one_mul]

/-! ### The differential of `D` -/

section Differential

variable (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A)

/-- The differential of `D`, defined by
$\partial(dx\cdot b)=d(\partial x)\cdot b+(-1)^{|x|}dx\cdot\partial b$, which is formula (3) of
[Avr98, Proposition 6.2.3] with the right action. -/
noncomputable def gammaDifferentialsDifferential :
    (G.Variable →₀ A) →ₗ[R] (G.Variable →₀ A) :=
  Finsupp.lsum ℕ fun j ↦
    ((LinearMap.toSpanSingleton Aᵐᵒᵖ (G.Variable →₀ A)
      (G.universalGammaDerivation (d (G.generator j)))).restrictScalars R).comp
        (MulOpposite.opLinearEquiv R).toLinearMap +
      (-1 : R) ^ G.varDegree j • (Finsupp.lsingle j).comp d

/-- The differential of `D` on the elements $dx\cdot b$:
$\partial(dx\cdot b)=d(\partial x)\cdot b+(-1)^{|x|}dx\cdot\partial b$. -/
theorem gammaDifferentialsDifferential_single (j : G.Variable) (b : A) :
    G.gammaDifferentialsDifferential d (Finsupp.single j b) =
      G.universalGammaDerivation (d (G.generator j)) ⋆ b +
        (-1 : R) ^ G.varDegree j • Finsupp.single j (d b) :=
  Finsupp.lsum_single ℕ _ j b

variable [IsDifferentialGradedAlgebra 𝒜 d]

/-- The differential of `D` raises cohomological degrees by one. -/
theorem gammaDifferentialsDifferential_mem {k : ℤ} {c : G.Variable →₀ A}
    (hc : c ∈ G.gammaDifferentialsGrade k) :
    G.gammaDifferentialsDifferential d c ∈ G.gammaDifferentialsGrade (k + 1) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun j _ ↦ ?_
  have hx : G.generator j ∈ cohomologicalGrade 𝒜 (-(G.varDegree j : ℤ)) := by
    rw [cohomologicalGrade_neg_natCast]
    exact G.generator_mem_grade j
  rw [gammaDifferentialsDifferential_single]
  refine add_mem ?_ (Submodule.smul_mem _ _ (G.single_mem_gammaDifferentialsGrade j ?_))
  · have h := G.op_smul_mem_gammaDifferentialsGrade
      (G.universalGammaDerivation_mem (d_mem_cohomologicalGrade 𝒜 d hx)) (hc j)
    rwa [show -(G.varDegree j : ℤ) + 1 + (k + G.varDegree j) = k + 1 by ring] at h
  · rw [add_right_comm]
    exact d_mem_cohomologicalGrade 𝒜 d (hc j)

/-- The Leibniz rule of the differential of `D` for a homogeneous element `c` of `D`, of
cohomological degree `n`, and an arbitrary element `a` of the algebra:
$\partial(c\cdot a)=\partial(c)\cdot a+(-1)^nc\cdot\partial a$. -/
theorem gammaDifferentialsDifferential_smul {n : ℤ} {c : G.Variable →₀ A}
    (hc : c ∈ G.gammaDifferentialsGrade n) (a : A) :
    G.gammaDifferentialsDifferential d (c ⋆ a) = G.gammaDifferentialsDifferential d c ⋆ a +
      DifferentialGraded.gradedSign R n • (c ⋆ d a) := by
  have key : ∀ (j : G.Variable) (b : A), b ∈ cohomologicalGrade 𝒜 (n + G.varDegree j) →
      ∀ m : ℤ, ∀ a ∈ cohomologicalGrade 𝒜 m,
      G.gammaDifferentialsDifferential d (Finsupp.single j b ⋆ a) =
        G.gammaDifferentialsDifferential d (Finsupp.single j b) ⋆ a +
          DifferentialGraded.gradedSign R n • (Finsupp.single j b ⋆ d a) := by
    intro j b hb m a ha
    have hs : (-1 : R) ^ G.varDegree j * DifferentialGraded.gradedSign R (n + G.varDegree j) =
        DifferentialGraded.gradedSign R n := by
      rw [DifferentialGraded.gradedSign_add, mul_left_comm, DifferentialGraded.gradedSign,
        DifferentialGraded.gradedSign, Int.natAbs_natCast, ← pow_add, ← two_mul,
        (even_two_mul _).neg_one_pow, mul_one]
    have e : ∀ b' a' : A, Finsupp.single j b' ⋆ a' = Finsupp.single j (b' * a') := fun b' a' ↦ by
      rw [Finsupp.smul_single, op_smul_eq_mul]
    rw [e, e, gammaDifferentialsDifferential_single, gammaDifferentialsDifferential_single,
      d_mul_of_mem_cohomologicalGrade 𝒜 d hb ha, ← Int.cast_smul_eq_zsmul R,
      DifferentialGraded.intCast_negOnePow, Finsupp.single_add, ← Finsupp.smul_single,
      smul_add ((-1 : R) ^ G.varDegree j), smul_smul, hs, smul_add (MulOpposite.op a),
      smul_comm (MulOpposite.op a) ((-1 : R) ^ G.varDegree j), e, MulOpposite.op_mul, mul_smul,
      add_assoc]
  induction a using DirectSum.Decomposition.inductionOn (cohomologicalGrade 𝒜) with
  | zero => simp
  | @homogeneous m a =>
    rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ key j (c j) (hc j) m a a.2
  | add a a' ha ha' =>
    rw [MulOpposite.op_add, add_smul, map_add, ha, ha', map_add, MulOpposite.op_add, add_smul,
      add_smul, smul_add]
    abel

/-- The differential of `D` at `dx` is `d(∂x)`. -/
theorem gammaDifferentialsDifferential_universalGammaDerivation_generator (j : G.Variable) :
    G.gammaDifferentialsDifferential d (G.universalGammaDerivation (G.generator j)) =
      G.universalGammaDerivation (d (G.generator j)) := by
  rw [universalGammaDerivation_generator, gammaDifferentialsDifferential_single,
    MulOpposite.op_one, one_smul,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) (SetLike.one_mem_graded 𝒜),
    Finsupp.single_zero, smul_zero, add_zero]

/-- Formula (3) of [Avr98, Proposition 6.2.3] for the differential of `D`, as printed:
$\partial(b(dx))=\partial(b)(dx)+(-1)^{|b|}b\,d(\partial(x))$ for homogeneous `b`, with the left
action $b\cdot v=(-1)^{|b||v|}v\cdot b$. -/
theorem gammaDifferentialsDifferential_leftSMul {i : ℕ} {b : A} (hb : b ∈ 𝒜 i)
    (j : G.Variable) :
    G.gammaDifferentialsDifferential d
        (leftSMul 𝒜 G.gammaDifferentialsGrade b (Finsupp.single j 1)) =
      leftSMul 𝒜 G.gammaDifferentialsGrade (d b) (Finsupp.single j 1) +
        (-1 : R) ^ i • leftSMul 𝒜 G.gammaDifferentialsGrade b
          (G.universalGammaDerivation (d (G.generator j))) := by
  have hx : G.generator j ∈ cohomologicalGrade 𝒜 (-(G.varDegree j : ℤ)) := by
    rw [cohomologicalGrade_neg_natCast]
    exact G.generator_mem_grade j
  have hx1 := G.universalGammaDerivation_mem hx
  have hv := G.universalGammaDerivation_mem (d_mem_cohomologicalGrade 𝒜 d hx)
  rw [← G.universalGammaDerivation_generator j, leftSMul_of_mem_of_mem hb hx1,
    leftSMul_of_mem_of_mem hb hv, Int.natAbs_neg, Int.natAbs_natCast, map_smul,
    G.gammaDifferentialsDifferential_smul d hx1 b,
    G.gammaDifferentialsDifferential_universalGammaDerivation_generator d,
    DifferentialGraded.gradedSign, Int.natAbs_neg, Int.natAbs_natCast]
  cases i with
  | zero =>
    rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) hb,
      leftSMul_of_mem 𝒜 0 hx1]
    simp
  | succ i =>
    have hs1 : (-1 : R) ^ ((i + 1) * G.varDegree j) * (-1) ^ G.varDegree j =
        (-1) ^ (i * G.varDegree j) := by
      rw [← pow_add]
      exact neg_one_pow_congr (by simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one]; tauto)
    have hs2 : (-1 : R) ^ (i + 1) * (-1) ^ ((i + 1) * (-(G.varDegree j : ℤ) + 1).natAbs) =
        (-1) ^ ((i + 1) * G.varDegree j) := by
      rw [← pow_add]
      exact neg_one_pow_congr (by
        simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, Int.natAbs_even, Int.even_add,
          even_neg, Int.even_coe_nat, Int.not_even_one]; tauto)
    rw [leftSMul_of_mem_of_mem (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) hb) hx1,
      Int.natAbs_neg, Int.natAbs_natCast, smul_add, smul_smul, smul_smul, hs1, hs2, add_comm]

variable [IsCompatibleWithDifferential γ d]

/-- The commutator $\partial\circ d-d\circ\partial$ of the universal Γ-derivation with the
differentials is a Γ-derivation of homological degree `-1` ([Avr98, proof of Proposition 6.2.3]: "A
short computation shows that $\partial\circ d-d\circ\partial\colon A\langle X\rangle\to D$ is an
$A$–linear Γ-derivation"). -/
theorem isGammaDerivation_gammaDifferentialsDifferential_comp_sub :
    G.IsGammaDerivation G.gammaDifferentialsGrade (-1)
      (G.gammaDifferentialsDifferential d ∘ₗ G.universalGammaDerivation -
        G.universalGammaDerivation ∘ₗ d) := by
  have hδ : G.IsGammaDerivation G.gammaDifferentialsGrade (-0) G.universalGammaDerivation := by
    rw [neg_zero]
    exact G.isGammaDerivation_universalGammaDerivation
  have h := hδ.comp_sub_smul_comp (d := d)
    (fun hv ↦ G.gammaDifferentialsDifferential_mem d hv)
    fun hv _ ↦ G.gammaDifferentialsDifferential_smul d hv _
  rwa [DifferentialGraded.gradedSign_zero, one_smul, zero_add] at h

/-- **The universal Γ-derivation is a chain map**: $\partial\circ d=d\circ\partial$
([Avr98, proof of Proposition 6.2.3]: the Γ-derivation $\partial\circ d-d\circ\partial$ "is
trivial on $X$, hence $\partial\circ d=d\circ\partial$"). -/
theorem gammaDifferentialsDifferential_universalGammaDerivation (a : A) :
    G.gammaDifferentialsDifferential d (G.universalGammaDerivation a) =
      G.universalGammaDerivation (d a) := by
  have h := (G.isGammaDerivation_gammaDifferentialsDifferential_comp_sub d).ext_of_generator
    (G.isGammaDerivation_zero G.gammaDifferentialsGrade (-1)) fun j ↦ by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        G.gammaDifferentialsDifferential_universalGammaDerivation_generator d, sub_self,
        LinearMap.zero_apply]
  simpa [sub_eq_zero] using LinearMap.congr_fun h a

/-- The differential of `D` has square zero ([Avr98, proof of Proposition 6.2.3]:
"$\partial^2(dx)=d(\partial^2(x))=0$ for all $x\in X$, so $\partial^2=0$"). -/
theorem gammaDifferentialsDifferential_comp_self :
    G.gammaDifferentialsDifferential d ∘ₗ G.gammaDifferentialsDifferential d = 0 := by
  refine Finsupp.lhom_ext fun j b ↦ ?_
  have hx : G.generator j ∈ cohomologicalGrade 𝒜 (-(G.varDegree j : ℤ)) := by
    rw [cohomologicalGrade_neg_natCast]
    exact G.generator_mem_grade j
  have h1 := G.gammaDifferentialsDifferential_smul d (G.universalGammaDerivation_mem hx)
  have h2 := G.gammaDifferentialsDifferential_smul d
    (G.universalGammaDerivation_mem (d_mem_cohomologicalGrade 𝒜 d hx))
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← G.universalGammaDerivation_generator_smul,
    h1, G.gammaDifferentialsDifferential_universalGammaDerivation d, map_add,
    LinearMap.map_smul, h1, G.gammaDifferentialsDifferential_universalGammaDerivation d, h2,
    G.gammaDifferentialsDifferential_universalGammaDerivation d,
    IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜), IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜),
    map_zero, smul_zero, zero_add, MulOpposite.op_zero, zero_smul, smul_zero, add_zero,
    DifferentialGraded.gradedSign_succ, neg_smul, neg_add_cancel]

end Differential

/-! ### The DG module of Γ-differentials -/

section GammaDifferentials

variable (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]

/-- **Proposition 6.2.3** [Avr98]: the DG module $\mathrm{Diff}^\gamma_PP\langle X\rangle$ of
Γ-differentials of a graded divided power polynomial algebra `A = P⟨X⟩` with differential `d`.

Source statement: "There exist a semi-free DG module $\mathrm{Diff}^\gamma_AA\langle X\rangle$
over $A\langle X\rangle$ and a degree zero chain Γ-derivation
$d\colon A\langle X\rangle\to\mathrm{Diff}^\gamma_AA\langle X\rangle$ such that
(1) $\mathrm{Diff}^\gamma_AA\langle X\rangle^\natural$ has a basis $dX=\{dx:|dx|=|x|\}_{x\in X}$
over $A\langle X\rangle^\natural$.
(2) $d(x)=dx$ for all $x\in X$.
(3) $\partial(b(dx))=\partial(b)(dx)+(-1)^{|b|}b\,d(\partial(x))$ for all $b\in A\langle X\rangle$.
(4) The map $\beta\mapsto\beta\circ d$ is a natural in $U$ isomorphism
$\mathrm{Hom}_{A\langle X\rangle}(\mathrm{Diff}^\gamma_AA\langle X\rangle,U)\to
\mathrm{Der}^\gamma_A(A\langle X\rangle,U)$ of DG modules over $A\langle X\rangle$, with inverse
given by $\tilde\vartheta(\sum_{x\in X}a_xdx)=\sum_{x\in X}(-1)^{|\vartheta||a_x|}a_x\vartheta(x)$."

The module is the free right module `G.Variable →₀ A` on the symbols `dx = Finsupp.single x 1`,
identified by `gammaDifferentialsEquiv`, graded by `gammaDifferentialsGrade`, with the
differential defined by (3). The conventions (right action for the print's left action,
cohomological for homological degrees) are those of the module docstring of `GammaDerivation`.
The derivation `d` is `universalGammaDerivation`: it is a Γ-derivation of degree zero
(`isGammaDerivation_universalGammaDerivation`) and a chain map
(`gammaDifferentialsEquiv_d_universalGammaDerivation`). Semi-freeness and (1) are
`isSemiFree_gammaDifferentials`, (2) is `universalGammaDerivation_generator`, (3) is
`gammaDifferentialsEquiv_d_single` with the right action and
`gammaDifferentialsEquiv_d_leftSMul` as printed, and (4) is
`bijective_comp_universalGammaDerivation` with its companions.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "coefficients in degree 0, variables in positive degree"]
noncomputable def gammaDifferentials :
    DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d) where
  M := G.Variable →₀ A
  rmodule := inferInstanceAs (Module Aᵐᵒᵖ (G.Variable →₀ A))
  isScalarTower := inferInstanceAs (IsScalarTower R Aᵐᵒᵖ (G.Variable →₀ A))
  grading := G.gammaDifferentialsGrade
  smul_mem _ _ _ _ hx ha := G.op_smul_mem_gammaDifferentialsGrade hx ha
  d := G.gammaDifferentialsDifferential d
  d_comp_d := G.gammaDifferentialsDifferential_comp_self d
  d_mem _ _ hx := G.gammaDifferentialsDifferential_mem d hx
  leibniz n _ x a hx _ := by
    rw [← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow]
    exact G.gammaDifferentialsDifferential_smul d hx a

/-- The underlying module of the DG module of Γ-differentials is the free right module on the
symbols `dx`: the family $(c_x)_x$ is the element $\sum_xdx\cdot c_x$
([Avr98, Proposition 6.2.3 (1)]). -/
noncomputable def gammaDifferentialsEquiv :
    (G.gammaDifferentials d).M ≃ₗ[R] (G.Variable →₀ A) :=
  LinearEquiv.refl R (G.Variable →₀ A)

/-- The coordinates of the DG module of Γ-differentials respect the right action. -/
theorem gammaDifferentialsEquiv_smul (a : A) (v : (G.gammaDifferentials d).M) :
    G.gammaDifferentialsEquiv d (MulOpposite.op a • v) =
      MulOpposite.op a • G.gammaDifferentialsEquiv d v :=
  rfl

/-- The coordinates of the DG module of Γ-differentials respect the gradings. -/
theorem gammaDifferentialsEquiv_mem_iff (k : ℤ) (v : (G.gammaDifferentials d).M) :
    G.gammaDifferentialsEquiv d v ∈ G.gammaDifferentialsGrade k ↔
      v ∈ (G.gammaDifferentials d).grading k :=
  Iff.rfl

/-- **Proposition 6.2.3 (3)** [Avr98], with the right action:
$\partial(dx\cdot b)=d(\partial x)\cdot b+(-1)^{|x|}dx\cdot\partial b$. -/
theorem gammaDifferentialsEquiv_d_single (j : G.Variable) (b : A) :
    G.gammaDifferentialsEquiv d ((G.gammaDifferentials d).d
        ((G.gammaDifferentialsEquiv d).symm (Finsupp.single j b))) =
      MulOpposite.op b • G.universalGammaDerivation (d (G.generator j)) +
        (-1 : R) ^ G.varDegree j • Finsupp.single j (d b) :=
  G.gammaDifferentialsDifferential_single d j b

/-- **Proposition 6.2.3** [Avr98], the universal Γ-derivation is a chain map:
$\partial(d(a))=d(\partial a)$.

Source statement: "There exist a semi-free DG module $\mathrm{Diff}^\gamma_AA\langle X\rangle$ over
$A\langle X\rangle$ and a degree zero chain Γ-derivation $d\colon A\langle
X\rangle\to\mathrm{Diff}^\gamma_AA\langle X\rangle$ such that […]": the clause "chain Γ-derivation".

The differential of the DG module of Γ-differentials is read in the coordinates
`gammaDifferentialsEquiv`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(chain map), coefficients in degree 0, variables in positive degree"]
theorem gammaDifferentialsEquiv_d_universalGammaDerivation (a : A) :
    G.gammaDifferentialsEquiv d ((G.gammaDifferentials d).d
        ((G.gammaDifferentialsEquiv d).symm (G.universalGammaDerivation a))) =
      G.universalGammaDerivation (d a) :=
  G.gammaDifferentialsDifferential_universalGammaDerivation d a

/-- **Proposition 6.2.3 (1)** [Avr98]. The symbols `dx` form a basis of the module of
Γ-differentials over `A = P⟨X⟩`: every element is uniquely a finite sum $\sum_xdx\cdot c_x$.

Source statement: "(1) $\mathrm{Diff}^\gamma_AA\langle X\rangle^\natural$ has a basis
$dX=\{dx:|dx|=|x|\}_{x\in X}$ over $A\langle X\rangle^\natural$."

The basis is one of the right module; the degree of `dx` is
`single_one_mem_gammaDifferentialsGrade`. The conventions (right modules, cohomological degrees, a
Γ-derivation of homological degree `-n` having cohomological degree `n`) are those of the module
docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(1), coefficients in degree 0, variables in positive degree"]
theorem bijective_basisSum_gammaDifferentials :
    Function.Bijective (DifferentialGradedModule.basisSum (G.gammaDifferentials d) fun j ↦
      (G.gammaDifferentialsEquiv d).symm (Finsupp.single j 1)) := by
  have h : ∀ c : G.Variable →₀ A,
      (c.sum fun l a ↦ MulOpposite.op a • Finsupp.single l (1 : A)) = c := fun c ↦ by
    simp only [Finsupp.smul_single, op_smul_eq_mul, one_mul]
    exact Finsupp.sum_single c
  exact ⟨fun c c' hcc ↦ ((h c).symm.trans hcc).trans (h c'), fun c ↦ ⟨c, h c⟩⟩

/-- The module of Γ-differentials vanishes in nonnegative cohomological degrees. -/
theorem gammaDifferentials_grading_eq_bot (k : ℤ) (hk : -1 < k) :
    (G.gammaDifferentials d).grading k = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun c hc ↦ Finsupp.ext fun j ↦
    eq_zero_of_mem_cohomologicalGrade_of_pos 𝒜 (by have := G.varDegree_pos j; lia) (hc j)

/-- **Proposition 6.2.3** [Avr98], the DG module of Γ-differentials is semi-free. It vanishes in
nonnegative cohomological degrees and the symbols `dx`, of cohomological degree $-|x|$, form a basis
of its underlying graded module.

Source statement: "There exist a semi-free DG module $\mathrm{Diff}^\gamma_AA\langle X\rangle$ over
$A\langle X\rangle$ and a degree zero chain Γ-derivation $d\colon A\langle
X\rangle\to\mathrm{Diff}^\gamma_AA\langle X\rangle$ such that […]": the clause "a semi-free DG
module".

Semi-free modules are those of `DifferentialGradedModule.IsSemiFree` ([Avr98, §1.3]), in the
cohomological grading.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(semi-free), coefficients in degree 0, variables in positive degree"]
instance isSemiFree_gammaDifferentials : (G.gammaDifferentials d).IsSemiFree :=
  DifferentialGradedModule.isSemiFree_iff.2
    ⟨⟨-1, G.gammaDifferentials_grading_eq_bot d⟩, G.Variable, fun j ↦ -(G.varDegree j : ℤ),
      fun j ↦ Finsupp.single j (1 : A), fun j ↦ by
        have h := G.single_one_mem_gammaDifferentialsGrade j
        rwa [sub_zero] at h,
      G.bijective_basisSum_gammaDifferentials d⟩

/-- **Proposition 6.2.3 (3)** [Avr98]. The differential of the DG module of Γ-differentials on the
elements $b\,dx$, for homogeneous `b`.

Source statement: "(3) $\partial(b(dx))=\partial(b)(dx)+(-1)^{|b|}b\,d(\partial(x))$ for all $b\in
A\langle X\rangle$."

The left action is $b\cdot v=(-1)^{|b||v|}v\cdot b$ (`leftSMul`), and the differential is read in
the coordinates `gammaDifferentialsEquiv`; the formula with the right action is
`gammaDifferentialsEquiv_d_single`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.3" "(3), coefficients in degree 0, variables in positive degree"]
theorem gammaDifferentialsEquiv_d_leftSMul {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) (j : G.Variable) :
    G.gammaDifferentialsEquiv d ((G.gammaDifferentials d).d ((G.gammaDifferentialsEquiv d).symm
        (leftSMul 𝒜 G.gammaDifferentialsGrade b (Finsupp.single j 1)))) =
      leftSMul 𝒜 G.gammaDifferentialsGrade (d b) (Finsupp.single j 1) +
        (-1 : R) ^ i • leftSMul 𝒜 G.gammaDifferentialsGrade b
          (G.universalGammaDerivation (d (G.generator j))) :=
  G.gammaDifferentialsDifferential_leftSMul d hb j

end GammaDifferentials

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
