/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.Attribute

/-!
# The image of a stalk in the stalk at a generalization

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.stalkImage`: the image of `M_z → M_x`.
* `AlgebraicGeometry.Scheme.Modules.stalkCongrEquiv`: the isomorphism of the stalks at equal points.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Z : Scheme.{u}} (M : Z.Modules) {x z : Z}

/-- **Notation 4.12** (`not:partner`), the image of the localization map: the image of the stalk
`M_z` in the stalk `M_x` at a generalization `x` of `z`.

Source statement: "For a point $y^\prime$ of $S$, denote by $\omega_{Y_2,y^\prime}^\sharp$ the image
of the localization map from $\omega_{Y_2,y^\prime}$ to $\omega_{Y_2,\xi_2}$."

The source has the dualizing sheaf of $Y_2$ for `M` and $\xi_2$ for `x`. -/
@[paper Lan26n "not:partner" "the image of the localization map"]
def stalkImage (h : x ⤳ z) : AddSubgroup (M.presheaf.stalk x) :=
  (M.presheaf.stalkSpecializes h).hom.range

/-- The isomorphism of the stalks of `M` at equal points. -/
def stalkCongrEquiv (h : x = z) : M.presheaf.stalk x ≃+ M.presheaf.stalk z :=
  (M.presheaf.stalkCongr (.of_eq h)).addCommGroupIsoToAddEquiv

end AlgebraicGeometry.Scheme.Modules
