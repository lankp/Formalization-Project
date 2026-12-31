/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.CycleTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenUniversalProperty

/-!
# Adjoining finitely many divided power variables of one even degree

Let $A$ be a divided power differential graded algebra over $R$ and $z_1, \dots, z_r$ cycles of
odd degree $d$.  The algebra $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ of
[Avr98, Construction 6.1.1] is built here by adjoining the divided power variables of degree
$d + 1$ one at a time, each step being AxiomMath's `EvenVariableAlgebra` with the differential
`evenPolynomialDifferential`, and is again a divided power differential graded algebra.

## Main definitions

* `DividedPowers.TateResolution.TateDatum.adjoinEvenVariable`,
  `TateDatum.adjoinEvenVariableHom`, `TateDatum.adjoinEvenVariableGenerator`: the algebra
  $A\langle x \mid \partial x = z\rangle$, the inclusion of $A$ and the variable $x$.
* `DividedPowers.TateResolution.TateDatum.adjoinEvenVariables`,
  `TateDatum.adjoinEvenVariablesHom`, `TateDatum.adjoinEvenVariablesGenerator`: the algebra
  $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$, the inclusion of $A$ and the
  variables $x_i$.

## Main results

* `DividedPowers.TateResolution.EvenVariableAlgebra.eq_evenPolynomialDifferential`: a differential
  of $A\langle x\rangle$ compatible with the divided powers is determined by its restriction to
  $A$ and its value on $x$.
* `DividedPowers.TateResolution.isCompatibleWithDifferential_evenPolynomialDifferential`: the
  differential of $A\langle x\rangle$ is compatible with the divided powers.
* `DividedPowers.TateResolution.TateDatum.differential_adjoinEvenVariablesHom`,
  `TateDatum.differential_adjoinEvenVariablesGenerator`: the differential of
  $A\langle x_1, \dots, x_r\rangle$ restricts to that of $A$ and sends $x_i$ to $z_i$.

## Implementation notes

The variables are adjoined in the order $x_1, \dots, x_r$: the algebra for $r + 1$ cycles of $A$ is
the algebra for the images of $z_2, \dots, z_{r+1}$ in $A\langle x_1\rangle$.  So a statement about
$A\langle x_1, \dots, x_r\rangle$ is proved by induction on $r$ for all $A$ at once.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.
* [Stacks] The Stacks Project, Tags 09PI and 09PM.

## Tags

Tate resolution, divided power variable, differential graded algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] TateDatum.dga TateDatum.compatible

open EvenVariableAlgebra

/-! ### The differential of $A\langle x\rangle$ and the divided powers -/

section Compatibility

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  (γ : DividedPowerStructure 𝒜) (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 dA]
  (d : ℕ) [Fact (Even d)] (hd : 0 < d) (f : A)

omit [IsStrictlyGradedComm 𝒜] in
include hd in
/-- The variable $x$ of $A\langle x\rangle$, of positive even degree `d`, lies in the positive even
part. -/
theorem EvenVariableAlgebra.monomial_one_one_mem_positiveEvenPart :
    monomial 1 (1 : A) ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) :=
  mem_positiveEvenPart_of_even _ d hd Fact.out
    (by simpa using monomial_one_mem_grade 𝒜 d 1)

/-- In $A\langle x\rangle$, $a \cdot b x^{(n)} = (ab) x^{(n)}$ for $a$ in $A$. -/
theorem EvenVariableAlgebra.coeffEmbedding_mul_monomial (a b : A) (n : ℕ) :
    coeffEmbedding a * monomial n b = monomial n (a * b) := by
  simp [coeffEmbedding_apply, monomial_mul_monomial]

/-- A differential of $A\langle x\rangle$ compatible with the divided powers and with
$\partial x = f$ satisfies $\partial x^{(n+1)} = f x^{(n)}$. -/
theorem EvenVariableAlgebra.differential_monomial_one_succ
    (dExt : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A)
    [IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ) dExt]
    (hgen : dExt (monomial 1 1) = coeffEmbedding f) (n : ℕ) :
    dExt (monomial (n + 1) 1) = monomial n f := by
  rw [← evenVariableDividedPowerStructure_dpow_monomial_one 𝒜 γ d hd (n + 1),
    IsCompatibleWithDifferential.d_dpow n.succ_ne_zero
      (monomial_one_one_mem_positiveEvenPart 𝒜 d hd), hgen, Nat.succ_sub_one,
    evenVariableDividedPowerStructure_dpow_monomial_one, coeffEmbedding_mul_monomial, mul_one]

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- A differential of $A\langle x\rangle$ that is compatible with the divided powers, restricts to
the differential of $A$ and sends $x$ to $f$ has on $a x^{(n)}$ the value
$\partial(a)x^{(n)}+(-1)^{|a|}afx^{(n-1)}$ ([Avr98, Construction 6.1.1]). -/
theorem EvenVariableAlgebra.differential_monomial_eq
    (dExt : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A)
    [IsDifferentialGradedAlgebra (EvenVariableAlgebra.grade 𝒜 d) dExt]
    [IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ) dExt]
    (hbase : ∀ a : A, dExt (coeffEmbedding a) = coeffEmbedding (dA a))
    (hgen : dExt (monomial 1 1) = coeffEmbedding f) (n : ℕ) (a : A) :
    dExt (monomial n a) = evenPolynomialDifferential 𝒜 dA f (monomial n a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add, monomial_add, ha, hb]
  | @homogeneous k a =>
    have hgrade : coeffEmbedding (a : A) ∈ EvenVariableAlgebra.grade 𝒜 d k :=
      (coeffEmbedding_mem_grade_iff 𝒜 d k (a : A)).2 a.property
    rw [evenPolynomialDifferential_monomial, ← mul_one (a : A), ← coeffEmbedding_mul_monomial,
      IsDifferentialGradedAlgebra.leibniz (𝒜 := EvenVariableAlgebra.grade 𝒜 d) (d := dExt)
        hgrade (monomial_one_mem_grade 𝒜 d n), hbase, coeffEmbedding_mul_monomial, mul_one, mul_one]
    cases n with
    | zero =>
      have h1 : dExt (monomial 0 1) = 0 := IsDifferentialGradedAlgebra.d_grade_zero
        (𝒜 := EvenVariableAlgebra.grade 𝒜 d) (SetLike.one_mem_graded _)
      simp [h1]
    | succ n =>
      rw [differential_monomial_one_succ 𝒜 γ d hd f dExt hgen,
        signRingHom_of_mem 𝒜 1 k a.property]
      simp

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- A differential of $A\langle x\rangle$ that is compatible with the divided powers, restricts to
the differential of $A$ and sends $x$ to $f$ is the differential
$\partial\bigl(\sum a_i x^{(i)}\bigr) = \sum \partial(a_i) x^{(i)} +
\sum (-1)^{|a_i|} a_i f x^{(i-1)}$ of [Avr98, Construction 6.1.1], AxiomMath's
`evenPolynomialDifferential`. -/
theorem EvenVariableAlgebra.eq_evenPolynomialDifferential
    (dExt : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A)
    [IsDifferentialGradedAlgebra (EvenVariableAlgebra.grade 𝒜 d) dExt]
    [IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ) dExt]
    (hbase : ∀ a : A, dExt (coeffEmbedding a) = coeffEmbedding (dA a))
    (hgen : dExt (monomial 1 1) = coeffEmbedding f) :
    dExt = evenPolynomialDifferential 𝒜 dA f := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add n a x hx =>
    rw [map_add, map_add, hx, differential_monomial_eq 𝒜 γ dA d hd f dExt hbase hgen]

/-- For a cycle $f$ of degree $d - 1$, the differential of $A\langle x \mid \partial x = f\rangle$
is compatible with the divided powers: $\partial y^{(n)} = \partial(y)\, y^{(n-1)}$ for $y$ of
positive even degree. This is AxiomMath's lemma `evenPolynomialDifferential_compatible`, a part of
its theorem `existsUnique_differential_evenVariableAlgebra` (Stacks, Tag 09PM), on which the proof
rests. -/
theorem isCompatibleWithDifferential_evenPolynomialDifferential
    [IsCompatibleWithDifferential γ dA] (hf : f ∈ 𝒜 (d - 1)) (hdf : dA f = 0) :
    IsCompatibleWithDifferential (evenVariableDividedPowerStructure d hd γ)
      (evenPolynomialDifferential 𝒜 dA f) := by
  obtain ⟨dExt, ⟨hdga, hbase, hgen, hcomp⟩, -⟩ :=
    existsUnique_differential_evenVariableAlgebra 𝒜 γ dA d hd f hf hdf
  rwa [← eq_evenPolynomialDifferential 𝒜 γ dA d hd f dExt hbase hgen]

end Compatibility

/-! ### The algebras $A\langle x\rangle$ and $A\langle x_1, \dots, x_r\rangle$ -/

section Models

variable {R : Type u} [CommRing R]

/-- The divided power differential graded algebra $A\langle x \mid \partial x = z\rangle$ obtained
from $A$ by adjoining a divided power variable $x$ of degree $d + 1$ whose differential is the
cycle $z$ of odd degree $d$ ([Avr98, Construction 6.1.1]; Stacks, Tags 09PI and 09PM). -/
noncomputable def TateDatum.adjoinEvenVariable (B : TateDatum.{u, v} R) (d : ℕ) (hd : Odd d)
    (z : B.cycles d) : TateDatum.{u, v} R :=
  haveI : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  { algebra :=
      { carrier := EvenVariableAlgebra B.algebra.carrier
        ring := inferInstance
        algebra := inferInstance
        grade := EvenVariableAlgebra.grade B.algebra.grade (d + 1)
        graded := inferInstance
        strict := inferInstance
        gamma := evenVariableDividedPowerStructure (d + 1) d.succ_pos B.algebra.gamma }
    differential :=
      evenPolynomialDifferential B.algebra.grade B.differential (z : B.algebra.carrier)
    dga := evenPolynomialDifferential_isDGA B.algebra.grade B.differential d.succ_pos
      (by simpa using (mem_cycles_iff.1 z.2).1) (mem_cycles_iff.1 z.2).2
    compatible := isCompatibleWithDifferential_evenPolynomialDifferential B.algebra.grade
      B.algebra.gamma B.differential (d + 1) d.succ_pos _
      (by simpa using (mem_cycles_iff.1 z.2).1) (mem_cycles_iff.1 z.2).2 }

variable (B : TateDatum.{u, v} R) (d : ℕ) (hd : Odd d) (z : B.cycles d)

/-- The grading of $A\langle x\rangle$ is the one in which $x$ has degree $d + 1$. -/
theorem TateDatum.adjoinEvenVariable_grade :
    (B.adjoinEvenVariable d hd z).algebra.grade =
      EvenVariableAlgebra.grade B.algebra.grade (d + 1) :=
  rfl

/-- The differential of $A\langle x \mid \partial x = z\rangle$ is
$ax^{(n)}\mapsto\partial(a)x^{(n)}+(-1)^{|a|}azx^{(n-1)}$ ([Avr98, Construction 6.1.1]). -/
theorem TateDatum.adjoinEvenVariable_differential :
    (B.adjoinEvenVariable d hd z).differential =
      evenPolynomialDifferential B.algebra.grade B.differential (z : B.algebra.carrier) :=
  rfl

/-- The divided powers of $A\langle x\rangle$ are those of AxiomMath's
`evenVariableDividedPowerStructure` (Stacks, Tag 09PI). -/
theorem TateDatum.adjoinEvenVariable_gamma :
    haveI : Fact (Even (d + 1)) := ⟨hd.add_one⟩
    (B.adjoinEvenVariable d hd z).algebra.gamma =
      evenVariableDividedPowerStructure (d + 1) d.succ_pos B.algebra.gamma :=
  rfl

/-- The inclusion $A \to A\langle x\rangle$, a map of graded divided power algebras. -/
noncomputable def TateDatum.adjoinEvenVariableHom :
    GradedDPHom B.algebra (B.adjoinEvenVariable d hd z).algebra where
  hom := coeffAlgHom
  map_grade m a ha := (coeffEmbedding_mem_grade_iff B.algebra.grade (d + 1) m a).2 ha
  map_dpow n _ ha :=
    haveI : Fact (Even (d + 1)) := ⟨hd.add_one⟩
    dpow_coeffEmbedding (d + 1) d.succ_pos B.algebra.gamma n ha

/-- The inclusion $A \to A\langle x\rangle$ sends $a$ to the constant $a$. -/
@[simp]
theorem TateDatum.adjoinEvenVariableHom_hom_apply (a : B.algebra.carrier) :
    (B.adjoinEvenVariableHom d hd z).hom a = coeffEmbedding a :=
  rfl

/-- The inclusion $A \to A\langle x\rangle$ is injective. -/
theorem TateDatum.adjoinEvenVariableHom_injective :
    Function.Injective (B.adjoinEvenVariableHom d hd z).hom :=
  coeffEmbedding_injective

/-- The inclusion $A \to A\langle x\rangle$ commutes with the differentials. -/
theorem TateDatum.differential_adjoinEvenVariableHom (a : B.algebra.carrier) :
    (B.adjoinEvenVariable d hd z).differential ((B.adjoinEvenVariableHom d hd z).hom a) =
      (B.adjoinEvenVariableHom d hd z).hom (B.differential a) :=
  evenPolynomialDifferential_inclusion B.algebra.grade B.differential _ a

/-- The image in $A\langle x\rangle$ of a cycle of degree `m` of $A$, as a cycle of degree `m`. -/
noncomputable def TateDatum.adjoinEvenVariableCycle (m : ℕ) (x : B.cycles m) :
    (B.adjoinEvenVariable d hd z).cycles m :=
  ⟨(B.adjoinEvenVariableHom d hd z).hom x, mem_cycles_iff.2
    ⟨(B.adjoinEvenVariableHom d hd z).map_grade m _ (mem_cycles_iff.1 x.2).1, by
      rw [differential_adjoinEvenVariableHom, (mem_cycles_iff.1 x.2).2, map_zero]⟩⟩

/-- The underlying element of the image in $A\langle x\rangle$ of a cycle of $A$. -/
@[simp]
theorem TateDatum.coe_adjoinEvenVariableCycle (m : ℕ) (x : B.cycles m) :
    (B.adjoinEvenVariableCycle d hd z m x : (B.adjoinEvenVariable d hd z).algebra.carrier) =
      (B.adjoinEvenVariableHom d hd z).hom x :=
  rfl

/-- The variable $x$ of $A\langle x \mid \partial x = z\rangle$. -/
noncomputable def TateDatum.adjoinEvenVariableGenerator :
    (B.adjoinEvenVariable d hd z).algebra.carrier :=
  monomial 1 1

/-- The variable of $A\langle x\rangle$ is the element $x^{(1)}$ of AxiomMath's
`EvenVariableAlgebra`. -/
theorem TateDatum.adjoinEvenVariableGenerator_eq :
    B.adjoinEvenVariableGenerator d hd z = monomial 1 1 :=
  rfl

/-- The variable of $A\langle x\rangle$ is homogeneous of degree $d + 1$. -/
theorem TateDatum.adjoinEvenVariableGenerator_mem_grade :
    B.adjoinEvenVariableGenerator d hd z ∈
      (B.adjoinEvenVariable d hd z).algebra.grade (d + 1) := by
  have h := monomial_one_mem_grade B.algebra.grade (d + 1) 1
  rwa [one_mul] at h

/-- In $A\langle x \mid \partial x = z\rangle$, the differential of $x$ is $z$. -/
theorem TateDatum.differential_adjoinEvenVariableGenerator :
    (B.adjoinEvenVariable d hd z).differential (B.adjoinEvenVariableGenerator d hd z) =
      (B.adjoinEvenVariableHom d hd z).hom z :=
  evenPolynomialDifferential_generator B.algebra.grade B.differential

/-- The `n`-th divided power of the variable of $A\langle x\rangle$ is $x^{(n)}$. -/
theorem TateDatum.dpow_adjoinEvenVariableGenerator (n : ℕ) :
    (B.adjoinEvenVariable d hd z).algebra.gamma.dpow n (B.adjoinEvenVariableGenerator d hd z) =
      monomial n 1 :=
  haveI : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  evenVariableDividedPowerStructure_dpow_monomial_one B.algebra.grade
    B.algebra.gamma (d + 1) d.succ_pos n

/-- The variable of $A\langle x\rangle$ lies in the positive even part. -/
theorem TateDatum.adjoinEvenVariableGenerator_mem_positiveEvenPart :
    B.adjoinEvenVariableGenerator d hd z ∈
      positiveEvenPart (B.adjoinEvenVariable d hd z).algebra.grade :=
  haveI : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  monomial_one_one_mem_positiveEvenPart B.algebra.grade (d + 1) d.succ_pos

/-- The divided power differential graded algebra
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ obtained from $A$ by adjoining divided
power variables of degree $d + 1$ whose differentials are the cycles $z_1, \dots, z_r$ of odd
degree $d$ ([Avr98, Construction 6.1.1]): $x_1$ is adjoined first, then the variables killing the
images of $z_2, \dots, z_r$ in $A\langle x_1\rangle$. -/
noncomputable def TateDatum.adjoinEvenVariables (d : ℕ) (hd : Odd d) :
    (r : ℕ) → (B : TateDatum.{u, v} R) → (Fin r → B.cycles d) → TateDatum.{u, v} R
  | 0, B, _ => B
  | r + 1, B, z => TateDatum.adjoinEvenVariables d hd r (B.adjoinEvenVariable d hd (z 0))
      fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$, a map of graded divided power
algebras. -/
noncomputable def TateDatum.adjoinEvenVariablesHom (d : ℕ) (hd : Odd d) :
    (r : ℕ) → (B : TateDatum.{u, v} R) → (z : Fin r → B.cycles d) →
      GradedDPHom B.algebra (TateDatum.adjoinEvenVariables d hd r B z).algebra
  | 0, B, _ => GradedDPHom.id B.algebra
  | r + 1, B, z => (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
      fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).comp
        (B.adjoinEvenVariableHom d hd (z 0))

/-- The variables $x_1, \dots, x_r$ of $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$. -/
noncomputable def TateDatum.adjoinEvenVariablesGenerator (d : ℕ) (hd : Odd d) :
    (r : ℕ) → (B : TateDatum.{u, v} R) → (z : Fin r → B.cycles d) → Fin r →
      (TateDatum.adjoinEvenVariables d hd r B z).algebra.carrier
  | 0, _, _ => Fin.elim0
  | r + 1, B, z => Fin.cases
      ((TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).hom
          (B.adjoinEvenVariableGenerator d hd (z 0)))
      (TateDatum.adjoinEvenVariablesGenerator d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ))

/-- Adjoining no variable does not change the algebra. -/
theorem TateDatum.adjoinEvenVariables_zero (z : Fin 0 → B.cycles d) :
    TateDatum.adjoinEvenVariables d hd 0 B z = B :=
  rfl

/-- The algebra $A\langle x_1, \dots, x_{r+1}\rangle$ is obtained from $A\langle x_1\rangle$ by
adjoining the variables killing the images of $z_2, \dots, z_{r+1}$. -/
theorem TateDatum.adjoinEvenVariables_succ (r : ℕ) (z : Fin (r + 1) → B.cycles d) :
    TateDatum.adjoinEvenVariables d hd (r + 1) B z =
      TateDatum.adjoinEvenVariables d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ) :=
  rfl

/-- For no variable, the inclusion is the identity. -/
theorem TateDatum.adjoinEvenVariablesHom_zero (z : Fin 0 → B.cycles d) :
    TateDatum.adjoinEvenVariablesHom d hd 0 B z = GradedDPHom.id B.algebra :=
  rfl

/-- For no variable, the inclusion sends an element to itself. -/
@[simp]
theorem TateDatum.adjoinEvenVariablesHom_zero_hom_apply (z : Fin 0 → B.cycles d)
    (a : B.algebra.carrier) : (TateDatum.adjoinEvenVariablesHom d hd 0 B z).hom a = a :=
  rfl

/-- The inclusion of $A$ in $A\langle x_1, \dots, x_{r+1}\rangle$ is the composite of the inclusions
$A \to A\langle x_1\rangle \to A\langle x_1\rangle\langle x_2, \dots, x_{r+1}\rangle$. -/
theorem TateDatum.adjoinEvenVariablesHom_succ (r : ℕ) (z : Fin (r + 1) → B.cycles d) :
    TateDatum.adjoinEvenVariablesHom d hd (r + 1) B z =
      (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).comp
          (B.adjoinEvenVariableHom d hd (z 0)) :=
  rfl

/-- The inclusion of $A$ in $A\langle x_1, \dots, x_{r+1}\rangle$ on an element, as the composite
of the inclusions
$A \to A\langle x_1\rangle \to A\langle x_1\rangle\langle x_2, \dots, x_{r+1}\rangle$. -/
@[simp]
theorem TateDatum.adjoinEvenVariablesHom_succ_hom_apply (r : ℕ) (z : Fin (r + 1) → B.cycles d)
    (a : B.algebra.carrier) :
    (TateDatum.adjoinEvenVariablesHom d hd (r + 1) B z).hom a =
      (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).hom
          ((B.adjoinEvenVariableHom d hd (z 0)).hom a) :=
  rfl

/-- The first variable of $A\langle x_1, \dots, x_{r+1}\rangle$ is the image of the variable of
$A\langle x_1\rangle$. -/
@[simp]
theorem TateDatum.adjoinEvenVariablesGenerator_zero (r : ℕ) (z : Fin (r + 1) → B.cycles d) :
    TateDatum.adjoinEvenVariablesGenerator d hd (r + 1) B z 0 =
      (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).hom
          (B.adjoinEvenVariableGenerator d hd (z 0)) :=
  rfl

/-- The later variables of $A\langle x_1, \dots, x_{r+1}\rangle$ are the variables adjoined to
$A\langle x_1\rangle$. -/
@[simp]
theorem TateDatum.adjoinEvenVariablesGenerator_succ (r : ℕ) (z : Fin (r + 1) → B.cycles d)
    (i : Fin r) :
    TateDatum.adjoinEvenVariablesGenerator d hd (r + 1) B z i.succ =
      TateDatum.adjoinEvenVariablesGenerator d hd r (B.adjoinEvenVariable d hd (z 0))
        (fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)) i :=
  rfl

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$ is injective. -/
theorem TateDatum.adjoinEvenVariablesHom_injective (r : ℕ) (B : TateDatum.{u, v} R)
    (z : Fin r → B.cycles d) :
    Function.Injective (TateDatum.adjoinEvenVariablesHom d hd r B z).hom := by
  induction r generalizing B with
  | zero => exact Function.injective_id
  | succ r ih =>
    exact (ih (B.adjoinEvenVariable d hd (z 0)) _).comp
      (B.adjoinEvenVariableHom_injective d hd (z 0))

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$ commutes with the differentials. -/
theorem TateDatum.differential_adjoinEvenVariablesHom (r : ℕ) (B : TateDatum.{u, v} R)
    (z : Fin r → B.cycles d) (a : B.algebra.carrier) :
    (TateDatum.adjoinEvenVariables d hd r B z).differential
        ((TateDatum.adjoinEvenVariablesHom d hd r B z).hom a) =
      (TateDatum.adjoinEvenVariablesHom d hd r B z).hom (B.differential a) := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih =>
    exact (ih (B.adjoinEvenVariable d hd (z 0)) _ _).trans
      (congrArg _ (B.differential_adjoinEvenVariableHom d hd (z 0) a))

/-- The variables of $A\langle x_1, \dots, x_r\rangle$ are homogeneous of degree $d + 1$. -/
theorem TateDatum.adjoinEvenVariablesGenerator_mem_grade (r : ℕ) (B : TateDatum.{u, v} R)
    (z : Fin r → B.cycles d) (i : Fin r) :
    TateDatum.adjoinEvenVariablesGenerator d hd r B z i ∈
      (TateDatum.adjoinEvenVariables d hd r B z).algebra.grade (d + 1) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0)) _).map_grade
        _ _ (B.adjoinEvenVariableGenerator_mem_grade d hd (z 0))
    · exact ih (B.adjoinEvenVariable d hd (z 0)) _ j

/-- In $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$, the differential of $x_i$ is
$z_i$. -/
theorem TateDatum.differential_adjoinEvenVariablesGenerator (r : ℕ) (B : TateDatum.{u, v} R)
    (z : Fin r → B.cycles d) (i : Fin r) :
    (TateDatum.adjoinEvenVariables d hd r B z).differential
        (TateDatum.adjoinEvenVariablesGenerator d hd r B z i) =
      (TateDatum.adjoinEvenVariablesHom d hd r B z).hom (z i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (TateDatum.differential_adjoinEvenVariablesHom d hd r _ _ _).trans
        (congrArg _ (B.differential_adjoinEvenVariableGenerator d hd (z 0)))
    · exact ih (B.adjoinEvenVariable d hd (z 0)) _ j

/-- The variables of $A\langle x_1, \dots, x_r\rangle$ lie in the positive even part. -/
theorem TateDatum.adjoinEvenVariablesGenerator_mem_positiveEvenPart (r : ℕ)
    (z : Fin r → B.cycles d) (i : Fin r) :
    TateDatum.adjoinEvenVariablesGenerator d hd r B z i ∈
      positiveEvenPart (TateDatum.adjoinEvenVariables d hd r B z).algebra.grade :=
  mem_positiveEvenPart_of_even _ (d + 1) d.succ_pos hd.add_one
    (TateDatum.adjoinEvenVariablesGenerator_mem_grade d hd r B z i)

/-- The divided powers of the first variable of $A\langle x_1, \dots, x_{r+1}\rangle$ are the images
of the divided powers of the variable of $A\langle x_1\rangle$. -/
theorem TateDatum.dpow_adjoinEvenVariablesGenerator_zero (r : ℕ) (z : Fin (r + 1) → B.cycles d)
    (n : ℕ) :
    (TateDatum.adjoinEvenVariables d hd (r + 1) B z).algebra.gamma.dpow n
        (TateDatum.adjoinEvenVariablesGenerator d hd (r + 1) B z 0) =
      (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).hom
          ((B.adjoinEvenVariable d hd (z 0)).algebra.gamma.dpow n
            (B.adjoinEvenVariableGenerator d hd (z 0))) :=
  (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0)) _).map_dpow n _
    (B.adjoinEvenVariableGenerator_mem_positiveEvenPart d hd (z 0))

end Models

end DividedPowers.TateResolution
