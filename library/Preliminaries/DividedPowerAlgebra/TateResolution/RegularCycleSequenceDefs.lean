/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Regular sequences of homology classes of a differential graded algebra

Let $A$ be a graded algebra over $R$ with a differential $\partial$ and let $z_1, \dots, z_r$ be
cycles of degree $d$ with classes $w_1, \dots, w_r$ in $H(A)$.  For $d$ odd, an element $u$ of
degree $d$ of a graded commutative algebra $B$ is regular on $B$ if its annihilator is $Bu$
([Avr98, Example 6.1.2]), and the sequence $w_1, \dots, w_r$ is regular on $H(A)$ if $w_j$ is
regular on $H(A)/(w_1, \dots, w_{j-1})H(A)$ for every $j$.  This file states this property, and
the property that the classes $w_i$ generate $H(A)$ in the degrees at least $d$, on cycles
modulo boundaries.

## Main definitions

* `DividedPowers.TateResolution.IsRegularCycleSequence`: the classes of the cycles
  $z_1, \dots, z_r$ form a regular sequence on $H(A)$.
* `DividedPowers.TateResolution.IsHomologyGeneratedFrom`: $H_{d+n}(A) = \sum_i w_i H_n(A)$ for
  every $n$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2 and Proposition 6.1.7.

## Tags

regular sequence, homology, differential graded algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The classes $w_i$ of the cycles $z_1, \dots, z_r$ of degree $d$ form a regular sequence on
$H(A)$ in the sense of [Avr98, Example 6.1.2 and the paragraph before Proposition 6.1.7]: for
every $j$ and every class $h \in H_m(A)$, if $w_j h \in \sum_{i<j} w_i H_m(A)$ then
$h \in \sum_{i \le j} w_i H_{m-d}(A)$, which for $m < d$ reads $h = 0$.  Classes are written as
cycles modulo boundaries.  That the $z_i$ are cycles of degree $d$, and that
$(w_1, \dots, w_r)H(A) \ne H(A)$, is not part of the property.  For the
classes of cycles of arbitrary degrees the notion is `StrictCommDGAlgebra.IsRegularSequence`; for
one odd degree it follows from this one by `StrictCommDGAlgebra.isRegularSequence_ofFn`. -/
structure IsRegularCycleSequence (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A) (d : ℕ) {r : ℕ}
    (z : Fin r → A) : Prop where
  /-- In a degree $m < d$: if $w_j h \in \sum_{i<j} w_i H_m(A)$ then $h = 0$. -/
  exists_differential_eq_of_lt (j : Fin r) (m : ℕ) (hm : m < d) (a : A) (ha : a ∈ 𝒜 m)
    (hda : dA a = 0) (b : Fin r → A) (hb : ∀ i, b i ∈ 𝒜 m) (hdb : ∀ i, dA (b i) = 0) (c : A)
    (hc : c ∈ 𝒜 (d + m + 1)) (hac : z j * a = ∑ i ∈ Finset.Iio j, z i * b i + dA c) :
    ∃ c' ∈ 𝒜 (m + 1), dA c' = a
  /-- In a degree $d + n$: if $w_j h \in \sum_{i<j} w_i H_{d+n}(A)$ then
  $h \in \sum_{i \le j} w_i H_n(A)$. -/
  exists_eq_sum_mul_add_differential (j : Fin r) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (d + n))
    (hda : dA a = 0) (b : Fin r → A) (hb : ∀ i, b i ∈ 𝒜 (d + n)) (hdb : ∀ i, dA (b i) = 0)
    (c : A) (hc : c ∈ 𝒜 (d + (d + n) + 1))
    (hac : z j * a = ∑ i ∈ Finset.Iio j, z i * b i + dA c) :
    ∃ (a' : Fin r → A) (c' : A), (∀ i, a' i ∈ 𝒜 n) ∧ (∀ i, dA (a' i) = 0) ∧
      c' ∈ 𝒜 (d + n + 1) ∧ a = ∑ i ∈ Finset.Iic j, z i * a' i + dA c'

/-- The classes $w_i$ of the cycles $z_1, \dots, z_r$ of degree $d$ generate the homology of $A$
in the degrees at least $d$: $H_{d+n}(A) = \sum_i w_i H_n(A)$ for every $n$.  Classes are written
as cycles modulo boundaries. -/
def IsHomologyGeneratedFrom (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A) (d : ℕ) {ι : Type*}
    [Fintype ι] (z : ι → A) : Prop :=
  ∀ (n : ℕ), ∀ a ∈ 𝒜 (d + n), dA a = 0 →
    ∃ (a' : ι → A) (c' : A), (∀ i, a' i ∈ 𝒜 n) ∧ (∀ i, dA (a' i) = 0) ∧
      c' ∈ 𝒜 (d + n + 1) ∧ a = ∑ i, z i * a' i + dA c'

/-- The classes of the cycles $z_i$ of degree $d$ generate the homology in the degrees at least
$d$ if and only if every cycle of degree $d + n$ is a combination of the $z_i$ with cycles of
degree $n$ as coefficients, up to a boundary. -/
theorem isHomologyGeneratedFrom_iff {𝒜 : ℕ → Submodule R A} {dA : A →ₗ[R] A} {d : ℕ} {ι : Type*}
    [Fintype ι] {z : ι → A} :
    IsHomologyGeneratedFrom 𝒜 dA d z ↔ ∀ (n : ℕ), ∀ a ∈ 𝒜 (d + n), dA a = 0 →
      ∃ (a' : ι → A) (c' : A), (∀ i, a' i ∈ 𝒜 n) ∧ (∀ i, dA (a' i) = 0) ∧
        c' ∈ 𝒜 (d + n + 1) ∧ a = ∑ i, z i * a' i + dA c' :=
  Iff.rfl

end DividedPowers.TateResolution
