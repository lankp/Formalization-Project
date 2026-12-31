/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Open subschemes over a field

## Main definitions

* `DCAG.Toric.overOpen`: an open subscheme as a scheme over the base.
* `DCAG.Toric.overOpenι`: the inclusion of an open subscheme, over $k$.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {Z : Over (Spec (.of k))}

/-- An open subscheme of a scheme over `k` as a scheme over `k`. -/
noncomputable abbrev overOpen (W : Z.left.Opens) : Over (Spec (.of k)) :=
  Over.mk (W.ι ≫ Z.hom)

/-- The inclusion of an open subscheme, over `k`. -/
noncomputable abbrev overOpenι (W : Z.left.Opens) : overOpen W ⟶ Z :=
  Over.homMk W.ι

end DCAG.Toric
