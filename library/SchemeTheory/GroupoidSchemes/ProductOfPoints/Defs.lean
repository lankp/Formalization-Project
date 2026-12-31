/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Rational points in open subsets of a group scheme

## Main definitions

* `AlgebraicGeometry.Over.imagePoint`: the point in the image of a rational point.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.Over

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

/-- The point of the scheme `X` over `k` in the image of a rational point. -/
noncomputable def imagePoint (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) : X.left :=
  x.left (IsLocalRing.closedPoint k : Spec (.of k))

end AlgebraicGeometry.Over
