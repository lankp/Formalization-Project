/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The part of degree zero of the exterior algebra

The exterior power of degree $0$ of a module $M$ over $R$, as a submodule of the exterior
algebra, is the image of $R$.

## Main results

* `ExteriorAlgebra.exteriorPower_zero`: $\bigwedge^0 M = 1$.
* `ExteriorAlgebra.mem_exteriorPower_zero_iff`: the elements of degree $0$ are the scalars.

## Tags

exterior algebra, exterior power
-/

namespace ExteriorAlgebra

open scoped ExteriorAlgebra

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The exterior power of degree `0` is the image of the base ring. -/
theorem exteriorPower_zero : ⋀[R]^0 M = 1 :=
  pow_zero _

variable {R M}

/-- An element of the exterior algebra has degree `0` if and only if it is a scalar. -/
theorem mem_exteriorPower_zero_iff {x : ExteriorAlgebra R M} :
    x ∈ ⋀[R]^0 M ↔ ∃ r : R, algebraMap R (ExteriorAlgebra R M) r = x := by
  rw [exteriorPower_zero, Submodule.mem_one]

end ExteriorAlgebra
