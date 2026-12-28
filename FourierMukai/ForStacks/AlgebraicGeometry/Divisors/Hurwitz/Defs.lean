/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Finite
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
public import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme
public import StacksFrontier.Homology.DerivedCategory.LocallySmall

/-!
# The ramification divisor and the boundary of a finite cover

## Main definitions

* `AlgebraicGeometry.ramificationDivisor`: the divisor $\sum_{P'}(r_{P'} - 1)P'$.
* `AlgebraicGeometry.finiteBoundary`: the `ℚ`-divisor $\Delta_V$ of a finite cover.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (3)
  and Proposition 9.18.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W] [IsNormal W] [IsNoetherian W] [IsNoetherian V]
  [IsNormal V]

open Classical in
/-- The ramification divisor $\sum_{P'}(r_{P'} - 1)P'$ of a finite morphism `g : V ⟶ W`, where the
sum runs over all prime divisors of `V` ([Lan26m, Lemma 9.16 (3)]).  The scheme `W` has a dualizing
complex; hence almost all summands are zero. -/
noncomputable def ramificationDivisor (hW : IsExcellentOverRat W) (g : V ⟶ W) [IsFinite g]
    (hg : IsMaximallyDominating g)
    (hω : ∃ ω : quasiCoherentDerivedCategory W, IsDualizingComplex ω.obj) :
    AlgebraicCycle V ℤ where
  toFun x := if coheight x = 1 then g.ramificationIndex x - 1 else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := ⟨Set.univ, Filter.univ_mem,
    (finite_setOf_ramificationIndex_ne_one hW g hg hω).subset fun x ⟨_, hx⟩ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hx
      exact ⟨hx.1, fun h ↦ hx.2 (by rw [h]; rfl)⟩⟩

/-- The `ℚ`-divisor $\Delta_V = g^*\Delta - \sum_{P'}(r_{P'} - 1)P'$ on the source of a finite
morphism `g : V ⟶ W` ([Lan26m, Proposition 9.18]). -/
noncomputable def finiteBoundary (hW : IsExcellentOverRat W) (g : V ⟶ W) [IsFinite g]
    (hg : IsMaximallyDominating g)
    (hω : ∃ ω : quasiCoherentDerivedCategory W, IsDualizingComplex ω.obj)
    (Δ : AlgebraicCycle W ℚ) : AlgebraicCycle V ℚ :=
  finitePullback g Δ - (ramificationDivisor hW g hg hω).toRat

end AlgebraicGeometry
