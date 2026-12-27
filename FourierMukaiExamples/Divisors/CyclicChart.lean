/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.CyclicCover.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre

/-!
# Cyclic charts with $w = 2$ and $\zeta = -1$

Let `W` be a normal integral affine Noetherian scheme on which `2` is not zero, and `f` a nonzero
function on `W`.  Then $(W, 2, f^2, -1)$ is a cyclic chart of the divisor of `f`.  On the affine
line over $\mathbb{Q}$ with coordinate `X` this is a cyclic chart of the origin.

## Main definitions

* `FourierMukai.Examples.squareCyclicChart`: the cyclic chart $(W, 2, f^2, -1)$.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FourierMukai.Examples

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [AlgebraicGeometry.IsIntegral W]

/-- A function on `W` as a rational function. -/
@[expose] def toGenericFunctions (f : Γ(W, ⊤)) : W.GenericFunctions :=
  fun η ↦ W.presheaf.germ ⊤ η.1 (Opens.mem_top _) f

/-- The cyclic chart $(W, 2, f^2, -1)$ of the divisor of a nonzero function `f` on an affine scheme
`W`. -/
def squareCyclicChart [IsAffine W] (h2 : (2 : Γ(W, ⊤)) ≠ 0) {f : Γ(W, ⊤)} (hf : f ≠ 0) :
    CyclicChart W (principalCycle (toGenericFunctions f)) where
  opens := ⟨⊤, isAffineOpen_top W⟩
  isDomain := inferInstance
  w := 2
  one_le := one_le_two
  x := f ^ 2
  ne_zero := pow_ne_zero 2 hf
  eq_orderAt ψ hψ y _ _ := by
    obtain rfl : ψ = toGenericFunctions f ^ 2 := funext fun η ↦ (hψ η trivial).trans (map_pow _ f 2)
    refine (Scheme.orderAt_pow ?_ 2).symm
    exact (map_ne_zero_iff _ (germ_injective_of_isIntegral W _ _)).2 hf
  ζ := -1
  isPrimitiveRoot := .mk_of_lt _ two_pos neg_one_sq fun l h0 hl h ↦ by
    obtain rfl : l = 1 := by lia
    exact h2 (by linear_combination -h)

/-- The affine line over $\mathbb{Q}$ has a cyclic chart with $w = 2$, of the divisor of the
coordinate. -/
example : ∃ (_ : IsNormal (Spec (.of (Polynomial ℚ))))
    (E : AlgebraicCycle (Spec (.of (Polynomial ℚ))) ℤ) (c : CyclicChart _ E), c.w = 2 := by
  have : IsNormal (Spec (.of (Polynomial ℚ))) := isNormal_spec_of_isIntegrallyClosed _
  let e := (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv
  exact ⟨this, _, squareCyclicChart (f := e.symm Polynomial.X)
    ((map_ne_zero_iff e e.injective).1 (by rw [map_ofNat]; exact two_ne_zero))
    ((map_ne_zero_iff _ e.symm.injective).2 Polynomial.X_ne_zero), rfl⟩

end FourierMukai.Examples
