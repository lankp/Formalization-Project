/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# The morphism to a shifted complex defined by a cocycle, in each degree

## Main results

* `CochainComplex.HomComplex.Cocycle.equivHomShift_symm_f`: the components of the morphism of
  complexes $K \to L[n]$ defined by a cocycle of degree $n$ of $\operatorname{Hom}^\bullet(K, L)$.
-/

public section

open CategoryTheory

namespace CochainComplex.HomComplex.Cocycle

/-- The morphism of complexes $K \to L[n]$ defined by a cocycle $z$ of degree $n$ of
$\operatorname{Hom}^\bullet(K, L)$ is given in degree $i$ by the component $K^i \to L^{i + n}$ of
$z$. -/
theorem equivHomShift_symm_f {C : Type*} [Category* C] [Preadditive C] {K L : CochainComplex C ℤ}
    {n : ℤ} (z : Cocycle K L n) (i : ℤ) :
    (equivHomShift.symm z).f i = (z : Cochain K L n).v i (i + n) rfl := by
  simp [equivHomShift, Cochain.rightShift_v _ _ _ _ _ _ _ _ rfl]

end CochainComplex.HomComplex.Cocycle
