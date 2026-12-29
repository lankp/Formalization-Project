/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.MoreOnAlgebra.DiscreteValuationRing.RamificationIndex
public import Preliminaries.Tags.Attribute
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Ramification indices and the pullback of a divisor under a finite morphism

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.ramificationIndex`: the ramification index at a point.
* `AlgebraicGeometry.finitePullback`: the pullback of a `ℚ`-divisor along a finite morphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (2).
-/

@[expose] public section

open DCAG.DiscreteValuationRing.Ramification

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} (g : V ⟶ W)

/-- The ramification index of `g` at `x`: that of the local ring of `V` at `x` over the local ring
of `W` at `g x`. -/
noncomputable def Scheme.Hom.ramificationIndex (g : V ⟶ W) (x : V) : ℕ :=
  letI : Algebra (W.presheaf.stalk (g x)) (V.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  ramificationIdx (W.presheaf.stalk (g x)) (V.presheaf.stalk x)

/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz`), the pullback of a `ℚ`-divisor along a finite
morphism.

Source statement: "For a $\mathbb{Q}$-divisor $D$ on $W$, define $g^\ast D$ to be the
$\mathbb{Q}$-divisor on $V$ with coefficient $r_{P^\prime}\operatorname{coeff}_{g(P^\prime)}(D)$ at
$P^\prime$."

The coefficient is given by the same formula at every point. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(2, pullback of a divisor)"]
noncomputable def finitePullback [IsFinite g] (D : AlgebraicCycle W ℚ) : AlgebraicCycle V ℚ where
  toFun x := g.ramificationIndex x * D (g x)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' (g x) trivial
    exact ⟨g ⁻¹' t, g.continuous.continuousAt ht, (g.finite_preimage hfin).subset
      fun y hy ↦ ⟨hy.1, right_ne_zero_of_mul hy.2⟩⟩

end AlgebraicGeometry
