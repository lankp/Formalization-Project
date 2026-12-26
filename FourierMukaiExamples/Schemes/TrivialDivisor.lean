/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.CartierDivisorSheaf

/-!
# Example: the module of the trivial Cartier divisor

The inclusion of `𝒪_X(D)` in the sheaf of total quotient rings, for the trivial divisor `D`, is an
example of an embedding with divisor `D`.

## Main results

* `FourierMukai.Examples.isDivisorEmbedding_ι_zero`: the inclusion for the trivial divisor.
-/

universe u

namespace FourierMukai.Examples

open AlgebraicGeometry

/-- For the trivial Cartier divisor `D` of a scheme `X`, the inclusion of `𝒪_X(D)` in the sheaf of
total quotient rings is an embedding with divisor `D`. -/
theorem isDivisorEmbedding_ι_zero (X : Scheme.{u}) :
    IsDivisorEmbedding (Scheme.CartierDivisor.ι (0 : X.CartierDivisor)) 0 :=
  isDivisorEmbedding_ι 0

end FourierMukai.Examples
