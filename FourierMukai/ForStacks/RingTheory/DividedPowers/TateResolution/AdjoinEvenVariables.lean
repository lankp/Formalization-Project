/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.EvenVariableDatum
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.RegularCycleSequenceDefs
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StrictCommDGAlgebra

/-!
# Divided power variables over an algebra without divided powers

Let $A$ be a strictly graded-commutative differential graded algebra and $z_1, \dots, z_r$ cycles of
odd degree $d$.  This file constructs $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$,
with divided power variables of degree $d + 1$ ([Avr98, Construction 6.1.1]).  Its homology is
studied in `AdjoinEvenVariablesRegular`.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinEvenVariables`: the algebra
  $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinEvenVariablesHom`: the inclusion of $A$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `differential_adjoinEvenVariablesGenerator`: the differential of $x_i$ is $z_i$.
* `adjoinEvenVariablesHom_mul_mem_boundaries`: the product of $z_i$ with a cycle of $A$ is a
  boundary in $A\langle x_1, \dots, x_r\rangle$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.

## Tags

divided power variable, differential graded algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

open EvenVariableAlgebra

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R]

/-- The cycles of degree `m`.  An abbreviation, so that the statements about `homogeneousCycles`
apply to it as they stand. -/
abbrev cycles (B : StrictCommDGAlgebra.{u, v} R) (m : ℕ) : Submodule R B.carrier :=
  homogeneousCycles B.grade B.differential m

/-- An element is a cycle of degree `m` if and only if it is homogeneous of degree `m` and its
differential vanishes. -/
theorem mem_cycles_iff {B : StrictCommDGAlgebra.{u, v} R} {m : ℕ} {x : B.carrier} :
    x ∈ B.cycles m ↔ x ∈ B.grade m ∧ B.differential x = 0 :=
  mem_homogeneousCycles_iff

/-- The boundaries of degree `m`: the differentials of the elements of degree `m + 1`. -/
def boundaries (B : StrictCommDGAlgebra.{u, v} R) (m : ℕ) : Submodule R B.carrier :=
  homogeneousBoundaries B.grade B.differential m

/-- An element is a boundary of degree `m` if and only if it is the differential of an element
of degree `m + 1`. -/
theorem mem_boundaries_iff {B : StrictCommDGAlgebra.{u, v} R} {m : ℕ} {x : B.carrier} :
    x ∈ B.boundaries m ↔ ∃ b ∈ B.grade (m + 1), B.differential b = x :=
  mem_homogeneousBoundaries_iff

/-! ### Adjoining divided power variables -/

/-- The algebra $A\langle x \mid \partial x = z\rangle$ with a divided power variable $x$ of degree
$d + 1$ whose differential is the cycle $z$ of odd degree $d$ ([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinEvenVariable (B : StrictCommDGAlgebra.{u, v} R) (d : ℕ) (hd : Odd d)
    (z : B.cycles d) : StrictCommDGAlgebra.{u, v} R :=
  haveI : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  { carrier := EvenVariableAlgebra B.carrier
    grade := EvenVariableAlgebra.grade B.grade (d + 1)
    differential := evenPolynomialDifferential B.grade B.differential (z : B.carrier)
    dga := evenPolynomialDifferential_isDGA B.grade B.differential (d + 1) d.succ_pos _
      (by simpa using (mem_cycles_iff.1 z.2).1) (mem_cycles_iff.1 z.2).2 }

variable (B : StrictCommDGAlgebra.{u, v} R) (d : ℕ) (hd : Odd d) (z : B.cycles d)

/-- The grading of $A\langle x\rangle$ is the one in which $x$ has degree $d + 1$. -/
theorem adjoinEvenVariable_grade : (B.adjoinEvenVariable d hd z).grade =
    EvenVariableAlgebra.grade B.grade (d + 1) :=
  rfl

/-- The differential of $A\langle x \mid \partial x = z\rangle$ is that of
[Avr98, Construction 6.1.1]. -/
theorem adjoinEvenVariable_differential : (B.adjoinEvenVariable d hd z).differential =
    evenPolynomialDifferential B.grade B.differential (z : B.carrier) :=
  rfl

/-- The inclusion $A \to A\langle x\rangle$. -/
noncomputable def adjoinEvenVariableHom :
    B.carrier →ₐ[R] (B.adjoinEvenVariable d hd z).carrier :=
  coeffAlgHom

/-- The inclusion $A \to A\langle x\rangle$ preserves the degrees. -/
theorem adjoinEvenVariableHom_mem_grade {m : ℕ} {a : B.carrier} (ha : a ∈ B.grade m) :
    B.adjoinEvenVariableHom d hd z a ∈ (B.adjoinEvenVariable d hd z).grade m :=
  (coeffEmbedding_mem_grade_iff B.grade (d + 1) m a).2 ha

/-- The inclusion $A \to A\langle x\rangle$ sends $a$ to the constant $a$. -/
@[simp]
theorem adjoinEvenVariableHom_apply (a : B.carrier) :
    (B.adjoinEvenVariableHom d hd z) a = coeffEmbedding a :=
  rfl

/-- The inclusion $A \to A\langle x\rangle$ commutes with the differentials. -/
theorem differential_adjoinEvenVariableHom (a : B.carrier) :
    (B.adjoinEvenVariable d hd z).differential ((B.adjoinEvenVariableHom d hd z) a) =
      (B.adjoinEvenVariableHom d hd z) (B.differential a) :=
  evenPolynomialDifferential_inclusion B.grade B.differential _ a

/-- The image in $A\langle x\rangle$ of a cycle of degree `m` of $A$, as a cycle of degree `m`. -/
noncomputable def adjoinEvenVariableCycle (m : ℕ) (x : B.cycles m) :
    (B.adjoinEvenVariable d hd z).cycles m :=
  ⟨(B.adjoinEvenVariableHom d hd z) x, mem_cycles_iff.2
    ⟨B.adjoinEvenVariableHom_mem_grade d hd z (mem_cycles_iff.1 x.2).1, by
      rw [differential_adjoinEvenVariableHom, (mem_cycles_iff.1 x.2).2, map_zero]⟩⟩

/-- The underlying element of the image in $A\langle x\rangle$ of a cycle of $A$. -/
@[simp]
theorem coe_adjoinEvenVariableCycle (m : ℕ) (x : B.cycles m) :
    (B.adjoinEvenVariableCycle d hd z m x : (B.adjoinEvenVariable d hd z).carrier) =
      (B.adjoinEvenVariableHom d hd z) x :=
  rfl

/-- The variable $x$ of $A\langle x \mid \partial x = z\rangle$. -/
noncomputable def adjoinEvenVariableGenerator :
    (B.adjoinEvenVariable d hd z).carrier :=
  monomial 1 1

/-- The variable of $A\langle x\rangle$ is homogeneous of degree $d + 1$. -/
theorem adjoinEvenVariableGenerator_mem_grade :
    B.adjoinEvenVariableGenerator d hd z ∈
      (B.adjoinEvenVariable d hd z).grade (d + 1) := by
  have h := monomial_one_mem_grade B.grade (d + 1) 1
  rwa [one_mul] at h

/-- In $A\langle x \mid \partial x = z\rangle$, the differential of $x$ is $z$. -/
theorem differential_adjoinEvenVariableGenerator :
    (B.adjoinEvenVariable d hd z).differential (B.adjoinEvenVariableGenerator d hd z) =
      (B.adjoinEvenVariableHom d hd z) z :=
  evenPolynomialDifferential_generator B.grade B.differential _

/-- The differential graded algebra
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ obtained from $A$ by adjoining divided
power variables of degree $d + 1$ whose differentials are the cycles $z_1, \dots, z_r$ of odd
degree $d$ ([Avr98, Construction 6.1.1]): $x_1$ is adjoined first, then the variables killing the
images of $z_2, \dots, z_r$ in $A\langle x_1\rangle$. -/
noncomputable def adjoinEvenVariables (d : ℕ) (hd : Odd d) :
    (r : ℕ) → (B : StrictCommDGAlgebra.{u, v} R) → (Fin r → B.cycles d) →
      StrictCommDGAlgebra.{u, v} R
  | 0, B, _ => B
  | r + 1, B, z => adjoinEvenVariables d hd r (B.adjoinEvenVariable d hd (z 0))
      fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$. -/
noncomputable def adjoinEvenVariablesHom (d : ℕ) (hd : Odd d) :
    (r : ℕ) → (B : StrictCommDGAlgebra.{u, v} R) → (z : Fin r → B.cycles d) →
      B.carrier →ₐ[R] (adjoinEvenVariables d hd r B z).carrier
  | 0, B, _ => AlgHom.id R B.carrier
  | r + 1, B, z => (adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
      fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)).comp
        (B.adjoinEvenVariableHom d hd (z 0))

/-- The variables $x_1, \dots, x_r$ of $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$. -/
noncomputable def adjoinEvenVariablesGenerator (d : ℕ) (hd : Odd d) :
    (r : ℕ) → (B : StrictCommDGAlgebra.{u, v} R) → (z : Fin r → B.cycles d) → Fin r →
      (adjoinEvenVariables d hd r B z).carrier
  | 0, _, _ => Fin.elim0
  | r + 1, B, z => Fin.cases
      ((adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ))
          (B.adjoinEvenVariableGenerator d hd (z 0)))
      (adjoinEvenVariablesGenerator d hd r (B.adjoinEvenVariable d hd (z 0))
        fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ))

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$ preserves the degrees. -/
theorem adjoinEvenVariablesHom_mem_grade (r : ℕ) (B : StrictCommDGAlgebra.{u, v} R)
    (z : Fin r → B.cycles d) {m : ℕ} {a : B.carrier} (ha : a ∈ B.grade m) :
    adjoinEvenVariablesHom d hd r B z a ∈ (adjoinEvenVariables d hd r B z).grade m := by
  induction r generalizing B with
  | zero => exact ha
  | succ r ih =>
    exact ih (B.adjoinEvenVariable d hd (z 0)) _ (B.adjoinEvenVariableHom_mem_grade d hd (z 0) ha)

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$ commutes with the differentials. -/
theorem differential_adjoinEvenVariablesHom (r : ℕ) (B : StrictCommDGAlgebra.{u, v} R)
    (z : Fin r → B.cycles d) (a : B.carrier) :
    (adjoinEvenVariables d hd r B z).differential
        ((adjoinEvenVariablesHom d hd r B z) a) =
      (adjoinEvenVariablesHom d hd r B z) (B.differential a) := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih =>
    exact (ih (B.adjoinEvenVariable d hd (z 0)) _ _).trans
      (congrArg _ (B.differential_adjoinEvenVariableHom d hd (z 0) a))

/-- The variables of $A\langle x_1, \dots, x_r\rangle$ are homogeneous of degree $d + 1$. -/
theorem adjoinEvenVariablesGenerator_mem_grade (r : ℕ) (B : StrictCommDGAlgebra.{u, v} R)
    (z : Fin r → B.cycles d) (i : Fin r) :
    adjoinEvenVariablesGenerator d hd r B z i ∈
      (adjoinEvenVariables d hd r B z).grade (d + 1) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact adjoinEvenVariablesHom_mem_grade d hd r (B.adjoinEvenVariable d hd (z 0)) _
        (B.adjoinEvenVariableGenerator_mem_grade d hd (z 0))
    · exact ih (B.adjoinEvenVariable d hd (z 0)) _ j

/-- In $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$, the differential of $x_i$ is
$z_i$. -/
theorem differential_adjoinEvenVariablesGenerator (r : ℕ) (B : StrictCommDGAlgebra.{u, v} R)
    (z : Fin r → B.cycles d) (i : Fin r) :
    (adjoinEvenVariables d hd r B z).differential
        (adjoinEvenVariablesGenerator d hd r B z i) =
      (adjoinEvenVariablesHom d hd r B z) (z i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (differential_adjoinEvenVariablesHom d hd r _ _ _).trans
        (congrArg _ (B.differential_adjoinEvenVariableGenerator d hd (z 0)))
    · exact ih (B.adjoinEvenVariable d hd (z 0)) _ j

/-- The inclusion $A \to A\langle x_1, \dots, x_r\rangle$ sends boundaries to boundaries. -/
theorem adjoinEvenVariablesHom_mem_boundaries (r : ℕ) (z : Fin r → B.cycles d) {m : ℕ}
    {a : B.carrier} (ha : a ∈ B.boundaries m) :
    (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries m := by
  obtain ⟨c, hc, rfl⟩ := mem_boundaries_iff.1 ha
  exact mem_boundaries_iff.2 ⟨_, adjoinEvenVariablesHom_mem_grade d hd r B z hc,
    differential_adjoinEvenVariablesHom d hd r B z c⟩

/-- In $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$, the product of $z_i$ and a cycle
$a$ of degree `n` of $A$ is a boundary: it is the differential of $x_i a$. -/
theorem adjoinEvenVariablesHom_mul_mem_boundaries (r : ℕ) (z : Fin r → B.cycles d)
    (i : Fin r) {n : ℕ} {a : B.carrier} (ha : a ∈ B.cycles n) :
    (adjoinEvenVariablesHom d hd r B z) (z i) *
        (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries (d + n) := by
  have hx := adjoinEvenVariablesGenerator_mem_grade d hd r B z i
  have ha' := adjoinEvenVariablesHom_mem_grade d hd r B z (mem_cycles_iff.1 ha).1
  refine mem_boundaries_iff.2 ⟨adjoinEvenVariablesGenerator d hd r B z i *
    (adjoinEvenVariablesHom d hd r B z) a, by
      simpa [add_right_comm] using SetLike.mul_mem_graded hx ha', ?_⟩
  rw [IsDifferentialGradedAlgebra.leibniz
      (𝒜 := (adjoinEvenVariables d hd r B z).grade) hx ha',
    differential_adjoinEvenVariablesGenerator,
    differential_adjoinEvenVariablesHom, (mem_cycles_iff.1 ha).2, map_zero,
    mul_zero, smul_zero, add_zero]

end StrictCommDGAlgebra

/-! ### Algebras with divided powers -/

namespace TateDatum

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict TateDatum.dga

variable {R : Type u} [CommRing R]

/-- The differential graded algebra underlying a divided power differential graded algebra. -/
def toStrictCommDGAlgebra (B : TateDatum.{u, v} R) : StrictCommDGAlgebra.{u, max u v} R where
  carrier := B.algebra.carrier
  grade := B.algebra.grade
  differential := B.differential

/-- Let $A$ be a divided power differential graded algebra.  There is a linear isomorphism from
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ to the algebra obtained by adjoining the
same variables to the differential graded algebra underlying $A$; it preserves and reflects the
cycles and the boundaries of each degree and is compatible with the maps from $A$. -/
theorem exists_linearEquiv_adjoinEvenVariables (d : ℕ) (hd : Odd d) (r : ℕ)
    (B : TateDatum.{u, v} R) (z : Fin r → B.cycles d) :
    ∃ G : (adjoinEvenVariables d hd r B z).algebra.carrier ≃ₗ[R]
        (StrictCommDGAlgebra.adjoinEvenVariables d hd r B.toStrictCommDGAlgebra z).carrier,
      (∀ m y, G y ∈ (StrictCommDGAlgebra.adjoinEvenVariables d hd r B.toStrictCommDGAlgebra
        z).cycles m ↔ y ∈ (adjoinEvenVariables d hd r B z).cycles m) ∧
      (∀ m y, G y ∈ (StrictCommDGAlgebra.adjoinEvenVariables d hd r B.toStrictCommDGAlgebra
        z).boundaries m ↔ y ∈ (adjoinEvenVariables d hd r B z).boundaries m) ∧
      ∀ a, G ((adjoinEvenVariablesHom d hd r B z).hom a) =
        StrictCommDGAlgebra.adjoinEvenVariablesHom d hd r B.toStrictCommDGAlgebra z a := by
  induction r generalizing B with
  | zero => exact ⟨LinearEquiv.refl R _, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  | succ r ih =>
    obtain ⟨G, h₁, h₂, h₃⟩ := ih (B.adjoinEvenVariable d hd (z 0)) fun i ↦
      B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ)
    exact ⟨G, h₁, h₂, fun a ↦ h₃ _⟩

end TateDatum

end DividedPowers.TateResolution
