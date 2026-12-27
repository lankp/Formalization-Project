/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Basic

/-!
# Powers of the root in a Kummer algebra

Let `K` be a field and $x \in K$ nonzero.  In the algebra $L = K[t]/(t^w - x)$ the class of `t` is a
unit.  For a ring `B` with a homomorphism to `K` and the integral closure `C` of `B` in `L`, the
`B`-submodule $t^a C$ of `L` is defined for every integer `a`.

## Main definitions

* `AdjoinRoot.unitRoot`: the class of `t` as a unit.
* `AdjoinRoot.cyclicModule`: the submodule $t^a C$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.36.
-/

@[expose] public noncomputable section

open Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {w : ℕ} {x : K} (B : Type*) [CommRing B] [Algebra B K]

/-- The class of `t` in $L = K[t]/(t^w - x)$ as a unit. -/
def unitRoot (hw : w ≠ 0) (hx : x ≠ 0) : (AdjoinRoot (X ^ w - C x))ˣ :=
  (isUnit_root_X_pow_sub_C hw hx).unit

/-- The `B`-submodule $t^a C$ of $L = K[t]/(t^w - x)$, for the integral closure `C` of `B` in `L`
and an integer `a` ([Lan26m, Lemma 9.36]). -/
def cyclicModule (hw : w ≠ 0) (hx : x ≠ 0) (a : ℤ) : Submodule B (AdjoinRoot (X ^ w - C x)) :=
  (Subalgebra.toSubmodule (integralClosure B _)).map
    (LinearMap.mulLeft B ((unitRoot hw hx ^ a : (AdjoinRoot (X ^ w - C x))ˣ) : _))

end AdjoinRoot
