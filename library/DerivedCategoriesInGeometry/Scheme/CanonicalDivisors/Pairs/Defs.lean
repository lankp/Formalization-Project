/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Defs
public import SchemeTheory.MorphismsOfSchemes.Birational.Defs
public import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs

/-!
# Pairs, klt and canonical pairs, and schemes of klt type

Let `W` be a normal Noetherian scheme with a dualizing complex.  The notions are defined with one
choice of a dualizing complex $\omega$ and a rational section `s`, and do not depend on it
([Lan26m, Remark 9.11]).  The print assumes that `W` is excellent and over `ℚ`; for pairs, klt pairs
and canonical pairs this is not needed, and for schemes and rings of klt type it is a part of the
notion.

## Main definitions

* `AlgebraicGeometry.IsPair`, `AlgebraicGeometry.IsKltPair`, `AlgebraicGeometry.IsCanonicalPair`:
  $(W, \Delta)$ is a pair, a klt pair, a canonical pair.
* `AlgebraicGeometry.IsKltType`, `AlgebraicGeometry.IsKltTypeRing`: schemes and rings of klt type.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9.
-/

@[expose] public section

open CategoryTheory Order
open DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

section Pair

variable {W : Scheme.{u}} [IsNoetherian W] [IsNormal W]

/-- **Definition 9.9 (2)** (`def:pairs`), pairs.

Source statement: "A pair $(W,\Delta)$ is $W$ with an effective $\mathbb{Q}$-divisor $\Delta$ such
that $K_W + \Delta$ is $\mathbb{Q}$-Cartier."

By `AlgebraicGeometry.isPair_iff` it does not matter for which $\omega$ and `s` the canonical
divisor $K_W$ is taken. -/
@[paper Lan26m "def:pairs" "(2)"]
structure IsPair (Δ : AlgebraicCycle W ℚ) : Prop where
  /-- The cycle `Δ` is a divisor. -/
  isWeilDivisor : Δ.IsWeilDivisor
  /-- The divisor `Δ` is effective. -/
  nonneg : 0 ≤ Δ
  /-- The divisor $K_W + \Delta$ is `ℚ`-Cartier. -/
  isRatCartier : ∃ (ω : quasiCoherentDerivedCategory W) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj), IsRatCartier (logCanonicalDivisor hω s Δ)

/-- **Definition 9.9 (5)** (`def:pairs`), klt pairs.

Source statement: "A pair $(W,\Delta)$ is klt (Kawamata log terminal) if $a(F, W,\Delta) > -1$ for
every prime divisor $F$ of every normal scheme $Y$ with a proper birational morphism $h\colon Y \to
W$."

The scheme `Y` is Noetherian, since `h` is of finite type; prime divisors are given by their generic
points.  By `AlgebraicGeometry.isKltPair_iff` it does not matter for which $\omega$ and `s` the
discrepancies are taken. -/
@[paper Lan26m "def:pairs" "(5, klt)"]
structure IsKltPair (Δ : AlgebraicCycle W ℚ) : Prop where
  /-- The cycle `Δ` is a divisor. -/
  isWeilDivisor : Δ.IsWeilDivisor
  /-- The divisor `Δ` is effective. -/
  nonneg : 0 ≤ Δ
  /-- The divisor $K_W + \Delta$ is `ℚ`-Cartier, and all discrepancies are greater than $-1$. -/
  exists_neg_one_lt_discrepancy : ∃ (ω : quasiCoherentDerivedCategory W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)),
    ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
      (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y

/-- **Definition 9.9 (5)** (`def:pairs`), canonical pairs.

Source statement: "It is canonical if $\operatorname{coeff}_P(\Delta) \leq 1$ for all $P$ and
$a(F, W,\Delta) \geq 0$ for every such $h$ and every $h$-exceptional $F$."

By `AlgebraicGeometry.isCanonicalPair_iff` it does not matter for which $\omega$ and `s` the
discrepancies are taken. -/
@[paper Lan26m "def:pairs" "(5, canonical)"]
structure IsCanonicalPair (Δ : AlgebraicCycle W ℚ) : Prop where
  /-- The cycle `Δ` is a divisor. -/
  isWeilDivisor : Δ.IsWeilDivisor
  /-- The divisor `Δ` is effective. -/
  nonneg : 0 ≤ Δ
  /-- The coefficients of `Δ` are at most one. -/
  le_one : ∀ x, Δ x ≤ 1
  /-- The divisor $K_W + \Delta$ is `ℚ`-Cartier, and the discrepancies of the exceptional prime
  divisors are nonnegative. -/
  exists_nonneg_discrepancy : ∃ (ω : quasiCoherentDerivedCategory W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)),
    ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
      (hh : IsBirational h) (y : Y), h.IsExceptionalPoint y → 0 ≤ discrepancy h hh hω s hΔ y

end Pair

/-- **Definition 9.9 (6)** (`def:pairs`), schemes of klt type.

Source statement: "The scheme $W$ is of klt type if there exists an effective $\mathbb{Q}$-divisor
$\Delta$ on $W$ such that $(W,\Delta)$ is a klt pair."

The assumptions of the print on `W`, to be excellent and over `ℚ`, are part of the notion; the
dualizing complex is part of the notion of a klt pair.  By `AlgebraicGeometry.isKltPair_iff` the
notion does not depend on the choice of $\omega$ and `s`. -/
@[paper Lan26m "def:pairs" "(6)"]
structure IsKltType (W : Scheme.{u}) [IsNoetherian W] [IsNormal W] : Prop
    extends IsExcellentOverRat W where
  /-- There is a klt pair on the scheme. -/
  exists_isKltPair : ∃ Δ : AlgebraicCycle W ℚ, IsKltPair Δ

/-- **Definition 9.9 (6)** (`def:pairs`), rings of klt type.

Source statement: "An excellent normal local $\mathbb{Q}$-algebra $A$ with a dualizing complex is of
klt type if $\operatorname{Spec}(A)$ is."

The ring `A` need not be local. -/
@[paper Lan26m "def:pairs" "(6, rings)"]
def IsKltTypeRing (A : Type u) [CommRing A] [IsNoetherianRing A] [IsNormal (Spec (.of A))] : Prop :=
  IsKltType (Spec (.of A))

end AlgebraicGeometry
