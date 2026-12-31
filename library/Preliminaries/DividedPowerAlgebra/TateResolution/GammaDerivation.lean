/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.Tags.Attribute

/-!
# Γ-derivations of a graded divided power polynomial algebra with values in a graded module

For a graded divided power polynomial algebra $P\langle X\rangle$ (AxiomMath's
`DividedPowers.TateResolution.GradedDividedPowerPolynomial`) and a graded module $U$ over it, a
$P$-linear Γ-derivation $\vartheta\colon P\langle X\rangle\to U$ is a homogeneous linear map
vanishing on $P$, satisfying the Leibniz rule
$\vartheta(bb')=\vartheta(b)b'+(-1)^{|b||\vartheta|}b\vartheta(b')$ and
$\vartheta(x^{(i)})=\vartheta(x)x^{(i-1)}$ on the variables of even degree
([Avr98, Remark 6.2.2]).

## Main definitions

* `DividedPowers.TateResolution.leftSMul`: the left action $b\cdot v=(-1)^{|b||v|}v\cdot b$ on a
  graded right module.
* `DividedPowers.TateResolution.GradedDividedPowerPolynomial.IsGammaDerivation`: Γ-derivations of
  homological degree `e` with values in a graded right module.

## Main results

* `…IsGammaDerivation.map_mul_of_mem_right`: the Leibniz rule for an arbitrary first factor.
* `…IsGammaDerivation.map_mul_leftSMul`: the Leibniz rule as printed, with the left action.
* `…IsGammaDerivation.ext_of_generator`: a Γ-derivation is determined by its values on the
  variables.
* `DividedPowers.TateResolution.op_smul_mem_grading`: a DG module over $P\langle X\rangle$ is a
  graded right module in the sense used here.

## Notation

* `v ⋆ a` (local): the right action `MulOpposite.op a • v` of `a : A` on `v : M`.

## Implementation notes

The print and the Lean statements use different conventions, related as follows.

* In [Avr98] modules are left modules, graded homologically, with the right action
  $vb=(-1)^{|v||b|}bv$; linear maps of degree $|\vartheta|$ commute with the left action up to
  the sign $(-1)^{|\vartheta||b|}$; Remark 6.2.2 begins "Let $U$ be a module over
  $A\langle X\rangle^\natural$", a graded module over the underlying graded algebra.
* Here the target is a graded right module over `A = P⟨X⟩`: a module `M` over `Aᵐᵒᵖ` (the right
  action of `a` being `MulOpposite.op a • v`, the print's right action) and over the ground ring
  `R`, with submodules `ℳ : ℤ → Submodule R M` graded cohomologically: the homological degree
  `m` is `ℳ (-m)`. What a statement needs of `(M, ℳ)` is assumed where it is used: the
  compatibility `IsScalarTower R Aᵐᵒᵖ M` of the two actions, the condition
  $\mathcal M^p\cdot A_i\subseteq\mathcal M^{p-i}$, and a decomposition
  `DirectSum.Decomposition ℳ` for the print's left action `leftSMul`.
* A DG module `U` over `regradedDifferentialGradedAlgebra 𝒜 d` (AxiomMath's right
  `DifferentialGradedModule`) is the case `M = U.M`, `ℳ = U.grading`, with the instances of `U`
  (`instModuleMulOppositeM`, `instIsScalarTowerMulOppositeM`, `op_smul_mem_grading`); its
  differential is not used by the notion of Γ-derivation.
* A Γ-derivation `ϑ` of homological degree `e` sends the homological degree `m` to the
  homological degree `m + e`, that is `𝒜 m` to `ℳ (-m - e)`.
* With the right action the printed Leibniz rule reads
  $\vartheta(bb')=\vartheta(b)\cdot b'+(-1)^{|b||b'|}\vartheta(b')\cdot b$, which is the field
  `map_mul`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.2.2.

## Tags

divided powers, derivation, Tate resolution, graded module
-/

@[expose] public section

universe u v w t

namespace DividedPowers.TateResolution

@[inherit_doc MulOpposite.op]
local notation:73 v:73 " ⋆ " a:74 => MulOpposite.op a • v

section LeftAction

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
  {M : Type t} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] (ℳ : ℤ → Submodule R M)
  [DirectSum.Decomposition ℳ]

/-- The left action $b\cdot v=(-1)^{|b||v|}v\cdot b$ of a graded algebra on a graded right
module over it, in terms of the right action: on `v` of cohomological degree `p` it is the right
action of `signRingHom 𝒜 p.natAbs b`. -/
noncomputable def leftSMul (b : A) (v : M) : M :=
  DirectSum.toAddMonoid (fun p : ℤ ↦
    (smulAddHom Aᵐᵒᵖ M (MulOpposite.op (signRingHom 𝒜 p.natAbs b))).comp
      (ℳ p).subtype.toAddMonoidHom) (DirectSum.decompose ℳ v)

variable {ℳ}

/-- The left action on a homogeneous element `v` of cohomological degree `p` is the right
action twisted by the grading sign of `p`. -/
theorem leftSMul_of_mem (b : A) {p : ℤ} {v : M} (hv : v ∈ ℳ p) :
    leftSMul 𝒜 ℳ b v = v ⋆ signRingHom 𝒜 p.natAbs b := by
  rw [leftSMul, DirectSum.decompose_of_mem _ hv]
  exact DirectSum.toAddMonoid_of _ _ _

variable (ℳ) in
/-- The left action is additive in the element of the module. -/
theorem leftSMul_add (b : A) (v w : M) :
    leftSMul 𝒜 ℳ b (v + w) = leftSMul 𝒜 ℳ b v + leftSMul 𝒜 ℳ b w := by
  rw [leftSMul, DirectSum.decompose_add]
  exact map_add _ _ _

variable {𝒜}

/-- The left action of a homogeneous `b` on a homogeneous `v`: $b\cdot v=(-1)^{|b||v|}v\cdot b$. -/
theorem leftSMul_of_mem_of_mem [IsScalarTower R Aᵐᵒᵖ M] {i : ℕ} {b : A} (hb : b ∈ 𝒜 i) {p : ℤ}
    {v : M} (hv : v ∈ ℳ p) : leftSMul 𝒜 ℳ b v = (-1 : R) ^ (i * p.natAbs) • (v ⋆ b) := by
  rw [leftSMul_of_mem 𝒜 b hv, signRingHom_of_mem 𝒜 p.natAbs i hb, MulOpposite.op_smul,
    smul_assoc, Nat.mul_comm]

end LeftAction

section DifferentialGradedModule

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d]
  (U : DifferentialGradedModule.{u, w, t} (regradedDifferentialGradedAlgebra 𝒜 d))

/-- The right action of `A` on a DG module over `regradedDifferentialGradedAlgebra 𝒜 d`, whose
underlying algebra is `A`. -/
noncomputable instance instModuleMulOppositeM : Module Aᵐᵒᵖ U.M :=
  U.rmodule

/-- The right action of `A` on a DG module over `regradedDifferentialGradedAlgebra 𝒜 d` is
compatible with the action of the ground ring. -/
instance instIsScalarTowerMulOppositeM : IsScalarTower R Aᵐᵒᵖ U.M :=
  U.isScalarTower

/-- A DG module `U` over `A = P⟨X⟩` with differential `d`, that is over
`regradedDifferentialGradedAlgebra 𝒜 d`, is a graded right module: the right action of an
element of homological degree `i` lowers the cohomological degree by `i`. This is how DG modules
over $P\langle X\rangle$ enter the statements on Γ-derivations, as the case `M = U.M`,
`ℳ = U.grading`. -/
theorem op_smul_mem_grading (p : ℤ) (i : ℕ) (v : U.M) (a : A) (hv : v ∈ U.grading p)
    (ha : a ∈ 𝒜 i) : MulOpposite.op a • v ∈ U.grading (p - i) :=
  U.smul_mem p (-(i : ℤ)) v a hv
    (show a ∈ cohomologicalGrade 𝒜 (-(i : ℤ)) by rwa [cohomologicalGrade_neg_natCast])

end DifferentialGradedModule

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}

/-- The divided powers of a variable of even degree are homogeneous. -/
theorem dpow_generator_mem_grade (G : GradedDividedPowerPolynomial 𝒜 γ ι) {j : G.Variable}
    (heven : Even (G.varDegree j)) (k : ℕ) :
    γ.dpow k (G.generator j) ∈ 𝒜 (k * G.varDegree j) := by
  rw [← G.variablePower_of_even heven]
  exact G.variablePower_mem_grade j k fun hodd ↦ absurd heven (Nat.not_even_iff_odd.2 hodd)

/-- **Remark 6.2.2** [Avr98], the definition of Γ-derivations. A `P`-linear Γ-derivation of
homological degree `e` of a graded divided power polynomial algebra `A = P⟨X⟩` with values in a
graded right module `M` over it: a linear map `ϑ : A → M` raising homological degrees by `e`,
vanishing on `P`, with the Leibniz rule and the rule for the divided powers of the variables of even
degree.

Source statement: "Let $U$ be a module over $A\langle X\rangle^\natural$. A map of $k$–modules
$\vartheta\colon A\langle X\rangle\to U$, such that $\vartheta(a)=0$ for all $a\in A$;
$\vartheta(bb')=\vartheta(b)b'+(-1)^{|b||\vartheta|}b\vartheta(b')$ for all $b,b'\in A\langle
X\rangle$; $\vartheta(x^{(i)})=\vartheta(x)x^{(i-1)}$ for all $x\in X_{\mathrm{even}}$ and all
$i\in\mathbb N$, is called an $A$–linear Γ-derivation".

The print's `A` is `P` and its $A\langle X\rangle$ is `A`. The fields render the conditions with the
right action of `A` on `M`, which is the action of `MulOpposite.op`; the print's left action is
$b\cdot v=(-1)^{|b||v|}v\cdot b$, so that its Leibniz rule reads $\vartheta(bb')=\vartheta(b)\cdot
b'+(-1)^{|b||b'|}\vartheta(b')\cdot b$ (`map_mul`; the printed form is
`IsGammaDerivation.map_mul_leftSMul`). The dictionary between the two conventions is in the module
docstring.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.2" "(definition), coefficients in degree 0, variables in positive degree"]
structure IsGammaDerivation (G : GradedDividedPowerPolynomial 𝒜 γ ι)
    {M : Type t} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] (ℳ : ℤ → Submodule R M)
    (e : ℤ) (ϑ : A →ₗ[R] M) : Prop where
  /-- "$\vartheta(a)=0$ for all $a\in A$": `ϑ` vanishes on the coefficients. -/
  map_coefficient (p : P) : ϑ (ι p) = 0
  /-- `ϑ` is homogeneous of homological degree `e`: it sends the homological degree `m`, which
  is the cohomological degree `-m`, to the homological degree `m + e`. -/
  map_mem {m : ℕ} {x : A} (hx : x ∈ 𝒜 m) : ϑ x ∈ ℳ (-(m : ℤ) - e)
  /-- "$\vartheta(bb')=\vartheta(b)b'+(-1)^{|b||\vartheta|}b\vartheta(b')$ for all
  $b,b'\in A\langle X\rangle$", with $b\vartheta(b')=(-1)^{|b|(|b'|+|\vartheta|)}\vartheta(b')b$
  written with the right action. -/
  map_mul {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    ϑ (x * y) = MulOpposite.op y • ϑ x + (-1 : R) ^ (i * j) • (MulOpposite.op x • ϑ y)
  /-- "$\vartheta(x^{(i)})=\vartheta(x)x^{(i-1)}$ for all $x\in X_{\mathrm{even}}$ and all
  $i\in\mathbb N$". -/
  map_dpow_generator (j : G.Variable) (hj : Even (G.varDegree j)) {k : ℕ} (hk : k ≠ 0) :
    ϑ (γ.dpow k (G.generator j)) =
      MulOpposite.op (γ.dpow (k - 1) (G.generator j)) • ϑ (G.generator j)

namespace IsGammaDerivation

variable {G : GradedDividedPowerPolynomial 𝒜 γ ι} {M : Type t} [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} {e : ℤ} {ϑ : A →ₗ[R] M}

/-- The Leibniz rule of a Γ-derivation for a homogeneous second factor `y` of degree `j` and an
arbitrary first factor `x`: $\vartheta(xy)=\vartheta(x)\cdot y+\vartheta(y)\cdot x'$, where `x'`
is the image of `x` under the grading sign `signRingHom 𝒜 j`. -/
theorem map_mul_of_mem_right [IsScalarTower R Aᵐᵒᵖ M] (h : G.IsGammaDerivation ℳ e ϑ) (x : A)
    {j : ℕ} {y : A} (hy : y ∈ 𝒜 j) : ϑ (x * y) = ϑ x ⋆ y + ϑ y ⋆ signRingHom 𝒜 j x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
    rw [signRingHom_of_mem 𝒜 j i x.2, MulOpposite.op_smul, smul_assoc, Nat.mul_comm]
    exact h.map_mul x.2 hy
  | add x x' hx hx' =>
    rw [add_mul, map_add, hx, hx', map_add, map_add, MulOpposite.op_add, add_smul, smul_add]
    abel

/-- The Leibniz rule of a Γ-derivation `ϑ` of homological degree `e` as printed in
[Avr98, Remark 6.2.2]: $\vartheta(bb')=\vartheta(b)b'+(-1)^{|b||\vartheta|}b\vartheta(b')$ for
homogeneous `b`, `b'`, with the left action $b\cdot v=(-1)^{|b||v|}v\cdot b$ on `M`. -/
theorem map_mul_leftSMul [IsScalarTower R Aᵐᵒᵖ M] [DirectSum.Decomposition ℳ]
    (h : G.IsGammaDerivation ℳ e ϑ) {i j : ℕ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    ϑ (x * y) = ϑ x ⋆ y + (-1 : R) ^ (i * e.natAbs) • leftSMul 𝒜 ℳ x (ϑ y) := by
  have hsign : (-1 : R) ^ (i * e.natAbs + i * (-(j : ℤ) - e).natAbs) = (-1) ^ (i * j) := by
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul, Int.natAbs_even, Int.even_sub, even_neg,
      Int.even_coe_nat]
    tauto
  rw [leftSMul_of_mem_of_mem hx (h.map_mem hy), smul_smul, ← pow_add, hsign]
  exact h.map_mul hx hy

/-- Two Γ-derivations which agree at `x` and at a homogeneous element `y` agree at `x * y`. -/
theorem apply_mul_eq [IsScalarTower R Aᵐᵒᵖ M] {ϑ' : A →ₗ[R] M} (h : G.IsGammaDerivation ℳ e ϑ)
    (h' : G.IsGammaDerivation ℳ e ϑ') {x y : A} {j : ℕ} (hy : y ∈ 𝒜 j) (hx0 : ϑ x = ϑ' x)
    (hy0 : ϑ y = ϑ' y) : ϑ (x * y) = ϑ' (x * y) := by
  rw [h.map_mul_of_mem_right x hy, h'.map_mul_of_mem_right x hy, hx0, hy0]

/-- Two Γ-derivations with the same values on the variables agree on the divided powers of the
variables of even degree. -/
theorem apply_dpow_generator_eq {ϑ' : A →ₗ[R] M} (h : G.IsGammaDerivation ℳ e ϑ)
    (h' : G.IsGammaDerivation ℳ e ϑ') (hgen : ∀ j, ϑ (G.generator j) = ϑ' (G.generator j))
    {j : G.Variable} (hj : Even (G.varDegree j)) (k : ℕ) :
    ϑ (γ.dpow k (G.generator j)) = ϑ' (γ.dpow k (G.generator j)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ϑ 1 = ϑ' 1 := by
      rw [← map_one ι, h.map_coefficient, h'.map_coefficient]
    rw [γ.dpow_zero (G.generator_mem_positiveEvenPart hj), h1]
  · rw [h.map_dpow_generator j hj hk.ne', h'.map_dpow_generator j hj hk.ne', hgen j]

/-- A Γ-derivation is determined by its values on the variables ([Avr98, Remark 6.2.2]: "In
particular, $\vartheta$ is determined by its value on $X$"). -/
theorem ext_of_generator [IsScalarTower R Aᵐᵒᵖ M] {ϑ' : A →ₗ[R] M}
    (h : G.IsGammaDerivation ℳ e ϑ) (h' : G.IsGammaDerivation ℳ e ϑ')
    (hgen : ∀ j, ϑ (G.generator j) = ϑ' (G.generator j)) : ϑ = ϑ' := by
  classical
  let _ : LinearOrder G.Variable := linearOrderOfSTO WellOrderingRel
  have hP (p : P) : ϑ (ι p) = ϑ' (ι p) := by rw [h.map_coefficient, h'.map_coefficient]
  have hpow (j : G.Variable) {k : ℕ} (hk : Odd (G.varDegree j) → k ≤ 1) :
      ϑ (G.variablePower j k) = ϑ' (G.variablePower j k) := by
    rcases Nat.even_or_odd (G.varDegree j) with he | ho
    · rw [G.variablePower_of_even he]
      exact h.apply_dpow_generator_eq h' hgen he k
    · have hk' := hk ho
      interval_cases k
      · simpa using hP 1
      · simpa using hgen j
  have hmon {ν : G.Variable →₀ ℕ} (hν : G.IsAdmissible ν) (L : List G.Variable) :
      ϑ (L.map fun j ↦ G.variablePower j (ν j)).prod =
        ϑ' (L.map fun j ↦ G.variablePower j (ν j)).prod := by
    induction L with
    | nil => simpa using hP 1
    | cons j L ih =>
      rw [List.map_cons, List.prod_cons]
      exact h.apply_mul_eq h' (SetLike.list_prod_map_mem_graded L (fun j ↦ ν j * G.varDegree j) _
        fun j _ ↦ G.variablePower_mem_grade j (ν j) (hν j)) (hpow j (hν j)) ih
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n x =>
    obtain ⟨c, hc, hcx⟩ := G.exists_monomialSumMap_eq n x.2
    rw [← hcx, monomialSumMap_apply, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν hν ↦ h.apply_mul_eq h' (G.coefficient_mem _)
      (hmon (hc ν hν).1 _) (hP _)

/-- The sum of two Γ-derivations of the same degree is a Γ-derivation. -/
protected theorem add {ϑ' : A →ₗ[R] M} (h : G.IsGammaDerivation ℳ e ϑ)
    (h' : G.IsGammaDerivation ℳ e ϑ') : G.IsGammaDerivation ℳ e (ϑ + ϑ') where
  map_coefficient p := by rw [LinearMap.add_apply, h.map_coefficient, h'.map_coefficient, add_zero]
  map_mem hx := add_mem (h.map_mem hx) (h'.map_mem hx)
  map_mul hx hy := by
    simp only [LinearMap.add_apply, h.map_mul hx hy, h'.map_mul hx hy, smul_add]
    abel
  map_dpow_generator j hj k hk := by
    simp only [LinearMap.add_apply, h.map_dpow_generator j hj hk, h'.map_dpow_generator j hj hk,
      smul_add]

/-- The difference of two Γ-derivations of the same degree is a Γ-derivation. -/
protected theorem sub {ϑ' : A →ₗ[R] M} (h : G.IsGammaDerivation ℳ e ϑ)
    (h' : G.IsGammaDerivation ℳ e ϑ') : G.IsGammaDerivation ℳ e (ϑ - ϑ') where
  map_coefficient p := by rw [LinearMap.sub_apply, h.map_coefficient, h'.map_coefficient, sub_zero]
  map_mem hx := sub_mem (h.map_mem hx) (h'.map_mem hx)
  map_mul hx hy := by
    simp only [LinearMap.sub_apply, h.map_mul hx hy, h'.map_mul hx hy, smul_sub]
    abel
  map_dpow_generator j hj k hk := by
    simp only [LinearMap.sub_apply, h.map_dpow_generator j hj hk, h'.map_dpow_generator j hj hk,
      smul_sub]

/-- The composite of a Γ-derivation into a DG module `U` with a homomorphism `β : U ⟶ V` of DG
modules is a Γ-derivation into `V`. -/
theorem comp_hom {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d]
    {U V : DifferentialGradedModule.{u, w, t} (regradedDifferentialGradedAlgebra 𝒜 d)}
    (β : U ⟶ V) {ϑ : A →ₗ[R] U.M} (h : G.IsGammaDerivation U.grading e ϑ) :
    G.IsGammaDerivation V.grading e (β.toFun ∘ₗ ϑ) where
  map_coefficient p := by rw [LinearMap.comp_apply, h.map_coefficient, map_zero]
  map_mem hx := β.map_grading _ _ (h.map_mem hx)
  map_mul hx hy := (congrArg β.toFun (h.map_mul hx hy)).trans ((β.toFun.map_add _ _).trans
    (congrArg₂ _ (β.map_smul _ _) ((β.toFun.map_smul _ _).trans (congrArg _ (β.map_smul _ _)))))
  map_dpow_generator j hj _ hk :=
    (congrArg β.toFun (h.map_dpow_generator j hj hk)).trans (β.map_smul _ _)

end IsGammaDerivation

end GradedDividedPowerPolynomial

end DividedPowers.TateResolution
