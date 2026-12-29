/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.Tags.Attribute

/-!
# Kummer algebras

The algebra $B[t_i : i \in \iota]/(t_i^w - a_i)$ obtained from a ring `B` by adjoining the roots of
order `w` of the members of a family $(a_i)$.

## Main definitions

* `KummerAlgebra`: the algebra $B[t_i]/(t_i^w - a_i)$.
* `KummerAlgebra.root`: the class of $t_i$.
* `IsPartOfRegularParametersAt`: the members of a family which vanish at a prime form part of a
  regular system of parameters of the local ring there.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.20.
-/

@[expose] public noncomputable section

open IsLocalRing

variable {B ι : Type*} [CommRing B]

/-- **Lemma 9.20** (`lem:vanishing-kummer`), the ring $B_3$: the algebra
$B[t_i : i \in \iota]/(t_i^w - a_i)$.

Source statement: "Pick a unit $u$ of $B_1$, an integer $w \geq 1$, and elements
$z_1, \ldots, z_c \in B_1$ with $c \geq 0$. [...]  Set
$B_3 := B_1[T,s_1,\dots,s_c]/(T^w - u, s_1^w - z_1,\dots,s_c^w - z_c)$."

It is the case of the family of `u` and $z_1, \dots, z_c$, indexed by `Option (Fin c)`.  A unit
vanishes at no point, so `u` needs no separate treatment.  It is an abbreviation so that the ring
and algebra structures of the quotient, and those over subrings of `B`, are found. -/
@[paper Lan26m "lem:vanishing-kummer" "(the ring)"]
abbrev KummerAlgebra (a : ι → B) (w : ℕ) : Type _ :=
  MvPolynomial ι B ⧸ Ideal.span (Set.range fun i ↦ MvPolynomial.X i ^ w - MvPolynomial.C (a i))

/-- The class $t_i$ of a variable in $B[t_i : i \in \iota]/(t_i^w - a_i)$. -/
def KummerAlgebra.root (a : ι → B) (w : ℕ) (i : ι) : KummerAlgebra a w :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The members of the family `a` which vanish at the prime ideal `p` form part of a regular system
of parameters of the local ring at `p`: they are linearly independent in its cotangent space.
For an enumeration of these members this is AxiomMath's
`IsLocalRing.IsPartOfRegularSystemOfParameters`, by `isPartOfRegularParametersAt_iff`. -/
def IsPartOfRegularParametersAt (a : ι → B) (p : Ideal B) [p.IsPrime] : Prop :=
  LinearIndependent (ResidueField (Localization.AtPrime p)) fun j : {j // a j ∈ p} ↦
    (maximalIdeal (Localization.AtPrime p)).toCotangent
      ⟨algebraMap B _ (a j), (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).2 j.2⟩
