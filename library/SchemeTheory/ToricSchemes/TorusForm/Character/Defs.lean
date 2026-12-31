/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# The characters of a torus in a field

## Main definitions

* `DCAG.Toric.character`: the characters $χ^u$ in `K`.
-/

@[expose] public section

open Module AddMonoidAlgebra

universe u

namespace DCAG.Toric

variable (k K : Type u) [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]

/-- The character $χ^u$ for `u` in `M`, as an invertible element of a field `K` over $k[M]$. -/
noncomputable def character (u : M) : Kˣ :=
  Units.map ((algebraMap k[M] K : k[M] →* K).comp (AddMonoidAlgebra.of k M))
    (toUnits (Multiplicative.ofAdd u))

end DCAG.Toric
