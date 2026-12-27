/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.ModuleOrder.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Existence
public import FourierMukai.Tags.Attribute

/-!
# The canonical divisor of a rational section

## Main definitions

* `AlgebraicGeometry.RationalSection.divisor`: the canonical divisor $K_W$ associated with a
  dualizing complex and a rational section.
* `AlgebraicGeometry.RationalSection.smul`: the multiple of a rational section by a rational
  function.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open CategoryTheory
open Stacks.Duality Stacks.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe w u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [HasDerivedCategory.{w} W.Modules]
  [IsNormal W] {ω : DerivedCategory W.Modules}

namespace RationalSection

/-- **Definition 9.9 (1)** (`def:pairs`), the canonical divisor $K_W$ associated with $\omega$ and
`s`: its coefficient at a prime divisor `P` is the order of `s` along `P`.

Source statement: "Write $s = \pi^{n_P}g$, where $g$ generates the stalk of $\omega_{W_1}$ at $\xi$,
$\pi$ is a uniformizer of $\mathcal{O}_{W,\xi}$, and $n_P \in \mathbb{Z}$.  […]  The Weil divisor
$K_{W_1} := \sum_P n_P P$ is the canonical divisor associated with $\omega^\bullet_W$ and $s$.  Let
$K_W$ be the sum of these divisors over all connected components."

It is characterized by `AlgebraicGeometry.RationalSection.isOrderAt_divisor` and
`AlgebraicGeometry.RationalSection.eq_divisor`.  `W` need not be excellent or over the rational
numbers. -/
@[paper Lan26m "def:pairs" "(1)"]
def divisor [IsLocallyNoetherian W] (hω : IsDualizingComplex ω) (s : RationalSection ω) :
    AlgebraicCycle W ℤ :=
  (existsUnique_divisor hω s).choose

/-- The multiple `f s`. -/
def smul (f : W.GenericFunctions) (hf : ∀ η, f η ≠ 0) (s : RationalSection ω) :
    RationalSection ω where
  degree := s.degree
  val η := f η • s.val η
  ne_zero η h := hf η (eq_zero_of_smul_eq_zero_of_mem_genericPoints η.2 h (s.ne_zero η))

end RationalSection

end AlgebraicGeometry
