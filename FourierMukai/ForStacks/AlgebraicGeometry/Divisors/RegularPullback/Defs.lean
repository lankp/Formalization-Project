/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Regular
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne
import FourierMukai.Tags.Attribute

/-!
# The pullback of a divisor along a regular morphism

The pullback of a divisor `D` along a regular morphism `p` of locally Noetherian schemes is the
divisor whose coefficient at a prime divisor of the source is the coefficient of `D` at its image,
if this is a prime divisor, and zero otherwise.  Unlike the pullback of `ℚ`-Cartier divisors it is
defined for every divisor, and for coefficients in any type with a zero.

## Main definitions

* `AlgebraicGeometry.AlgebraicCycle.regularPullback`: the pullback.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.28.
-/

@[expose] public section

open CategoryTheory Order Topology

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

open scoped Classical in
/-- **Definition 9.28** (`def:vanishing-regular-pullback`), the pullback along a regular morphism.

Source statement: "Let $p\colon W^\prime \to W$ be a regular morphism of normal Noetherian schemes.
For a $\mathbb{Q}$-divisor $D$ on $W$, define $p^\ast D$ to be the $\mathbb{Q}$-divisor on
$W^\prime$ whose coefficient at a prime divisor $P^\prime$ is as follows: if $p$ maps the generic
point of $P^\prime$ to the generic point of a prime divisor $P$ of $W$, the coefficient is
$\operatorname{coeff}_P(D)$; otherwise, it is $0$."

A prime divisor is given by its generic point, a point of codimension one.  The schemes are locally
Noetherian and need not be normal.  On `ℚ`-Cartier divisors this is the pullback of Definition 9.2
(2), by `AlgebraicGeometry.ratCartierPullback_eq_regularPullback`. -/
@[paper Lan26m "def:vanishing-regular-pullback"]
noncomputable def AlgebraicCycle.regularPullback {R : Type*} [Zero R] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (hp : p.IsRegular) (D : AlgebraicCycle Y R) : AlgebraicCycle X R where
  toFun x := if coheight x = 1 ∧ coheight (p x) = 1 then D (p x) else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    have := hp.flat
    obtain ⟨W, hW, hfin⟩ := D.supportLocallyFiniteWithinDomain' (p x) trivial
    obtain ⟨V, hV, h⟩ := exists_mem_nhds_finite_inter_setOf_coheight_eq_one (x := x)
      (T := D.toFun.support ∩ {y | coheight y = 1}) (fun _ ht ↦ ht.2)
      ⟨W, hW, hfin.subset (Set.inter_subset_inter_right _ Set.inter_subset_left)⟩
    refine ⟨V, hV, h.subset fun x' ⟨hx', h'⟩ ↦ ?_⟩
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := ite_ne_right_iff.1 h'
    exact ⟨hx', h₁, h₃, h₂⟩

end AlgebraicGeometry
