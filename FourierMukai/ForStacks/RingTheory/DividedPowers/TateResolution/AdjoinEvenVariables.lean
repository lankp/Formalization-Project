/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.EvenVariableDatum
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.RegularCycleSequence
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StrictCommDGAlgebra

/-!
# Divided power variables over an algebra without divided powers

Let $A$ be a strictly graded-commutative differential graded algebra and $z_1, \dots, z_r$ cycles of
odd degree $d$.  This file constructs $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$,
with divided power variables of degree $d + 1$, and shows that
$H(A)/(w_1, \dots, w_r)H(A) \to H(A\langle x_1, \dots, x_r\rangle)$ is an isomorphism if the classes
$w_i$ of the $z_i$ form a regular sequence ([Avr98, Proposition 6.1.7, (i) ⟹ (ii)]).

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinEvenVariables`: the algebra
  $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinEvenVariablesHom`: the inclusion of $A$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `exists_sub_adjoinEvenVariablesHom_mem_boundaries`: surjectivity.
* `exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries`,
  `mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt`: the kernel.
* `cycles_adjoinEvenVariables_le_boundaries`: if moreover the $w_i$ generate the homology in
  positive degrees, then $A\langle x_1, \dots, x_r\rangle$ is acyclic in positive degrees.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1 and Proposition 6.1.7.

## Tags

divided power variable, regular sequence, homology, differential graded algebra
-/

namespace DividedPowers.TateResolution

universe u v

open EvenVariableAlgebra

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R]

/-- The cycles of degree `m`. -/
abbrev cycles (B : StrictCommDGAlgebra.{u, v} R) (m : ℕ) : Submodule R B.carrier :=
  homogeneousCycles B.grade B.differential m

/-- An element is a cycle of degree `m` if and only if it is homogeneous of degree `m` and its
differential vanishes. -/
theorem mem_cycles_iff {B : StrictCommDGAlgebra.{u, v} R} {m : ℕ} {x : B.carrier} :
    x ∈ B.cycles m ↔ x ∈ B.grade m ∧ B.differential x = 0 :=
  mem_homogeneousCycles_iff

/-- The boundaries of degree `m`. -/
abbrev boundaries (B : StrictCommDGAlgebra.{u, v} R) (m : ℕ) : Submodule R B.carrier :=
  homogeneousBoundaries B.grade B.differential m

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
      (by simpa using z.2.1) z.2.2 }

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
  ⟨(B.adjoinEvenVariableHom d hd z) x, B.adjoinEvenVariableHom_mem_grade d hd z x.2.1,
    LinearMap.mem_ker.2 <| by
      rw [differential_adjoinEvenVariableHom, (mem_cycles_iff.1 x.2).2, map_zero]⟩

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
  obtain ⟨c, hc, rfl⟩ := ha
  exact ⟨_, adjoinEvenVariablesHom_mem_grade d hd r B z hc,
    differential_adjoinEvenVariablesHom d hd r B z c⟩

/-- In $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$, the product of $z_i$ and a cycle
$a$ of degree `n` of $A$ is a boundary: it is the differential of $x_i a$. -/
theorem adjoinEvenVariablesHom_mul_mem_boundaries (r : ℕ) (z : Fin r → B.cycles d)
    (i : Fin r) {n : ℕ} {a : B.carrier} (ha : a ∈ B.cycles n) :
    (adjoinEvenVariablesHom d hd r B z) (z i) *
        (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries (d + n) := by
  have hx := adjoinEvenVariablesGenerator_mem_grade d hd r B z i
  have ha' := adjoinEvenVariablesHom_mem_grade d hd r B z ha.1
  refine ⟨adjoinEvenVariablesGenerator d hd r B z i *
    (adjoinEvenVariablesHom d hd r B z) a, by
      simpa [add_right_comm] using SetLike.mul_mem_graded hx ha', ?_⟩
  rw [IsDifferentialGradedAlgebra.leibniz
      (𝒜 := (adjoinEvenVariables d hd r B z).grade) hx ha',
    differential_adjoinEvenVariablesGenerator,
    differential_adjoinEvenVariablesHom, (mem_cycles_iff.1 ha).2, map_zero,
    mul_zero, smul_zero, add_zero]

/-! ### Regular sequences -/

/-- If the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$, then the classes of the
images of $z_1, \dots, z_r$ form a regular sequence on
$H(A\langle x \mid \partial x = z_0\rangle)$ (used for [Avr98, Proposition 6.1.7]). -/
theorem isRegularCycleSequence_adjoinEvenVariable {r : ℕ}
    (z : Fin (r + 1) → B.cycles d)
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier)) :
    IsRegularCycleSequence (B.adjoinEvenVariable d hd (z 0)).grade
      (B.adjoinEvenVariable d hd (z 0)).differential d fun i : Fin r ↦
        (B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ) :
          (B.adjoinEvenVariable d hd (z 0)).carrier) :=
  hreg.evenVariable B.grade B.differential hd (fun i ↦ (z i).2.1) fun i ↦ (z i).2.2

/-- If the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$, every cycle of
$A\langle x \mid \partial x = z_0\rangle$ is the image of a cycle of $A$ plus a boundary (used for
[Avr98, Proposition 6.1.7]). -/
theorem exists_adjoinEvenVariableHom_add_differential {r : ℕ}
    (z : Fin (r + 1) → B.cycles d)
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier)) (n : ℕ)
    {y : (B.adjoinEvenVariable d hd (z 0)).carrier}
    (hy : y ∈ (B.adjoinEvenVariable d hd (z 0)).cycles n) :
    ∃ a ∈ B.cycles n, ∃ w ∈ (B.adjoinEvenVariable d hd (z 0)).grade (n + 1),
      y = (B.adjoinEvenVariableHom d hd (z 0)) a +
        (B.adjoinEvenVariable d hd (z 0)).differential w := by
  obtain ⟨a, ha, hda, w, hw, e⟩ := hreg.exists_coeffEmbedding_add_differential B.grade
    B.differential hd (z 0).2.1 (z 0).2.2 n hy.1 hy.2
  exact ⟨a, ⟨ha, hda⟩, w, hw, e⟩

/-- Let the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$ and let
$g \colon A\langle x \mid \partial x = z_0\rangle \to C$ preserve the degrees and commute with the
differentials.  An element
of $C$ that is, modulo boundaries, the image of a cycle of $A\langle x\rangle$ is, modulo
boundaries, the image of a cycle of $A$. -/
theorem exists_sub_map_adjoinEvenVariableHom_mem_boundaries {r : ℕ}
    (z : Fin (r + 1) → B.cycles d)
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier)) (C : StrictCommDGAlgebra.{u, v} R)
    (g : (B.adjoinEvenVariable d hd (z 0)).carrier →ₐ[R] C.carrier)
    (hgg : ∀ m, ∀ x ∈ (B.adjoinEvenVariable d hd (z 0)).grade m, g x ∈ C.grade m)
    (hg : ∀ x, C.differential (g x) =
      g ((B.adjoinEvenVariable d hd (z 0)).differential x)) (n : ℕ) (y : C.carrier)
    {a' : (B.adjoinEvenVariable d hd (z 0)).carrier}
    (ha' : a' ∈ (B.adjoinEvenVariable d hd (z 0)).cycles n)
    (hy' : y - g a' ∈ C.boundaries n) :
    ∃ a ∈ B.cycles n,
      y - g ((B.adjoinEvenVariableHom d hd (z 0)) a) ∈ C.boundaries n := by
  obtain ⟨a, ha, w, hw, rfl⟩ := B.exists_adjoinEvenVariableHom_add_differential d hd z hreg n ha'
  refine ⟨a, ha, ?_⟩
  have hw' : C.differential (g w) ∈ C.boundaries n := ⟨g w, hgg _ _ hw, rfl⟩
  have hsum := add_mem hy' hw'
  rwa [map_add, ← hg, sub_add_eq_sub_sub, sub_add_cancel] at hsum

variable (r : ℕ) (z : Fin r → B.cycles d)

/-- If the classes of the cycles $z_1, \dots, z_r$ of odd degree $d$ form a regular sequence on
$H(A)$, then $H(A) \to H(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is
surjective: every cycle of degree `n` is the image of a cycle of degree `n` of $A$ plus a boundary.
The kernel is described by
`exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries` in the
degrees at least $d$ and by
`mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt` in the degrees below $d$
(used for [Avr98, Proposition 6.1.7]). -/
theorem exists_sub_adjoinEvenVariablesHom_mem_boundaries
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier)) (n : ℕ)
    (y : (adjoinEvenVariables d hd r B z).carrier)
    (hy : y ∈ (adjoinEvenVariables d hd r B z).cycles n) :
    ∃ a ∈ B.cycles n, y - (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries n := by
  induction r generalizing B with
  | zero =>
    exact ⟨y, hy, 0, zero_mem _, (map_zero _).trans (sub_self y).symm⟩
  | succ r ih =>
    obtain ⟨a', ha', hy'⟩ := ih (B.adjoinEvenVariable d hd (z 0)) _
      (B.isRegularCycleSequence_adjoinEvenVariable d hd z hreg) y hy
    exact B.exists_sub_map_adjoinEvenVariableHom_mem_boundaries d hd z hreg _ _
      (fun _ _ ↦ adjoinEvenVariablesHom_mem_grade d hd r _ _)
      (differential_adjoinEvenVariablesHom d hd r _ _) n y ha' hy'

/-- If the classes $w_1, \dots, w_r$ of the cycles $z_1, \dots, z_r$ of odd degree $d$ form a
regular sequence on $H(A)$, then the kernel of
$H_{d+n}(A) \to H_{d+n}(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is
$\sum_i w_i H_n(A)$ (used for [Avr98, Proposition 6.1.7]). -/
theorem exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier)) (n : ℕ) (a : B.carrier)
    (ha : a ∈ B.cycles (d + n))
    (h : (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries (d + n)) :
    ∃ a' : Fin r → B.carrier, (∀ i, a' i ∈ B.cycles n) ∧
      a - ∑ i, (z i : B.carrier) * a' i ∈ B.boundaries (d + n) := by
  induction r generalizing B with
  | zero =>
    have h' : a ∈ B.boundaries (d + n) := h
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using h'⟩
  | succ r ih =>
    obtain ⟨b, hb, c, hc, hrel⟩ := ih (B.adjoinEvenVariable d hd (z 0)) _
      (B.isRegularCycleSequence_adjoinEvenVariable d hd z hreg) _
      (B.adjoinEvenVariableCycle d hd (z 0) (d + n) ⟨a, ha⟩).2 h
    obtain ⟨a', c', ha', hda', hc', hac⟩ := hreg.exists_sub_sum_mul_eq_differential
      B.grade B.differential hd (fun i ↦ (z i).2.1) (fun i ↦ (z i).2.2) n ha.1 ha.2 b
      (fun i ↦ (hb i).1) (fun i ↦ (hb i).2) hc hrel
    exact ⟨a', fun i ↦ ⟨ha' i, hda' i⟩, c', hc', hac.symm⟩

/-- If the classes of the cycles $z_1, \dots, z_r$ of odd degree $d$ form a regular sequence on
$H(A)$, then $H_m(A) \to H_m(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is
injective for $m < d$ (used for [Avr98, Proposition 6.1.7]). -/
theorem mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier)) (m : ℕ) (hm : m < d) (a : B.carrier)
    (ha : a ∈ B.cycles m)
    (h : (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries m) :
    a ∈ B.boundaries m := by
  induction r generalizing B with
  | zero => exact h
  | succ r ih =>
    obtain ⟨w, hw, hdw⟩ := ih (B.adjoinEvenVariable d hd (z 0)) _
      (B.isRegularCycleSequence_adjoinEvenVariable d hd z hreg) _
      (B.adjoinEvenVariableCycle d hd (z 0) m ⟨a, ha⟩).2 h
    exact exists_differential_eq_of_differential_eq_coeffEmbedding B.grade B.differential
      hd (z 0).2.1 (z 0).2.2 hm ha.1 ha.2 hw hdw

/-- If the classes $w_1, \dots, w_r$ of the cycles $z_1, \dots, z_r$ of odd degree $d$ form a
regular sequence on $H(A)$, generate $H_{d+n}(A)$ over $H_n(A)$ for every $n$, and
$H_m(A) = 0$ for $0 < m < d$, then every cycle of positive degree of
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ is a boundary: by
[Avr98, Proposition 6.1.7, (i) ⟹ (ii)], $H(A\langle X\rangle) = H(A)/(w_1, \dots, w_r)H(A)$. -/
theorem cycles_adjoinEvenVariables_le_boundaries
    (hreg : IsRegularCycleSequence B.grade B.differential d
      fun i ↦ (z i : B.carrier))
    (hgen : IsHomologyGeneratedFrom B.grade B.differential d
      fun i ↦ (z i : B.carrier))
    (hlow : ∀ m : ℕ, 0 < m → m < d → B.cycles m ≤ B.boundaries m) (m : ℕ) (hm : 0 < m) :
    (adjoinEvenVariables d hd r B z).cycles m ≤
      (adjoinEvenVariables d hd r B z).boundaries m := by
  intro y hy
  obtain ⟨a, ha, hya⟩ := exists_sub_adjoinEvenVariablesHom_mem_boundaries B d hd r z hreg m y hy
  rw [← sub_add_cancel y ((adjoinEvenVariablesHom d hd r B z) a)]
  refine add_mem hya ?_
  by_cases hmd : m < d
  · exact B.adjoinEvenVariablesHom_mem_boundaries d hd r z (hlow m hm hmd ha)
  · obtain ⟨n, rfl⟩ : ∃ n, m = d + n := ⟨m - d, by lia⟩
    obtain ⟨a', c', ha', hda', hc', rfl⟩ := hgen n a ha.1 ha.2
    rw [map_add, map_sum]
    refine add_mem (sum_mem fun i _ ↦ ?_) (B.adjoinEvenVariablesHom_mem_boundaries d hd r z
      ⟨c', hc', rfl⟩)
    rw [map_mul]
    exact B.adjoinEvenVariablesHom_mul_mem_boundaries d hd r z i ⟨ha' i, hda' i⟩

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

variable (B : TateDatum.{u, v} R) (d : ℕ) (hd : Odd d) (r : ℕ) (z : Fin r → B.cycles d)

/-- `StrictCommDGAlgebra.exists_sub_adjoinEvenVariablesHom_mem_boundaries` for an algebra with
divided powers: $H(A) \to H(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is
surjective if the classes of the $z_i$ form a regular sequence
(used for [Avr98, Proposition 6.1.7]). -/
theorem exists_sub_adjoinEvenVariablesHom_mem_boundaries
    (hreg : IsRegularCycleSequence B.algebra.grade B.differential d
      fun i ↦ (z i : B.algebra.carrier)) (n : ℕ)
    (y : (adjoinEvenVariables d hd r B z).algebra.carrier)
    (hy : y ∈ (adjoinEvenVariables d hd r B z).cycles n) :
    ∃ a ∈ B.cycles n, y - (adjoinEvenVariablesHom d hd r B z).hom a ∈
      (adjoinEvenVariables d hd r B z).boundaries n := by
  obtain ⟨G, h₁, h₂, h₃⟩ := exists_linearEquiv_adjoinEvenVariables d hd r B z
  obtain ⟨a, ha, h⟩ := B.toStrictCommDGAlgebra.exists_sub_adjoinEvenVariablesHom_mem_boundaries
    d hd r z hreg n (G y) ((h₁ n y).2 hy)
  exact ⟨a, ha, (h₂ n _).1 (by rw [map_sub, h₃ a]; exact h)⟩

/-- `StrictCommDGAlgebra.exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries`
for an algebra with divided powers: if the classes $w_i$ of the $z_i$ form a regular sequence, then
the kernel of $H_{d+n}(A) \to H_{d+n}(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is
$\sum_i w_i H_n(A)$ (used for [Avr98, Proposition 6.1.7]). -/
theorem exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries
    (hreg : IsRegularCycleSequence B.algebra.grade B.differential d
      fun i ↦ (z i : B.algebra.carrier)) (n : ℕ) (a : B.algebra.carrier)
    (ha : a ∈ B.cycles (d + n))
    (h : (adjoinEvenVariablesHom d hd r B z).hom a ∈
      (adjoinEvenVariables d hd r B z).boundaries (d + n)) :
    ∃ a' : Fin r → B.algebra.carrier, (∀ i, a' i ∈ B.cycles n) ∧
      a - ∑ i, (z i : B.algebra.carrier) * a' i ∈ B.boundaries (d + n) := by
  obtain ⟨G, -, h₂, h₃⟩ := exists_linearEquiv_adjoinEvenVariables d hd r B z
  exact B.toStrictCommDGAlgebra
    |>.exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries d hd r z hreg n a
      ha (h₃ a ▸ (h₂ _ _).2 h)

/-- `StrictCommDGAlgebra.mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt` for an
algebra with divided powers: if the classes of the $z_i$ form a regular sequence, then
$H_m(A) \to H_m(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is injective for
$m < d$ (used for [Avr98, Proposition 6.1.7]). -/
theorem mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt
    (hreg : IsRegularCycleSequence B.algebra.grade B.differential d
      fun i ↦ (z i : B.algebra.carrier)) (m : ℕ) (hm : m < d) (a : B.algebra.carrier)
    (ha : a ∈ B.cycles m)
    (h : (adjoinEvenVariablesHom d hd r B z).hom a ∈
      (adjoinEvenVariables d hd r B z).boundaries m) :
    a ∈ B.boundaries m := by
  obtain ⟨G, -, h₂, h₃⟩ := exists_linearEquiv_adjoinEvenVariables d hd r B z
  exact B.toStrictCommDGAlgebra.mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt
    d hd r z hreg m hm a ha (h₃ a ▸ (h₂ _ _).2 h)

end TateDatum

end DividedPowers.TateResolution
