/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.StableOpen.Smul.Defs

/-!
# The restriction of an action and the inclusion
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

theorem IsStable.smul_comp_overOpenι {W : Z.left.Opens} (h : IsStable T W) :
    h.smul ≫ overOpenι W = T ◁ overOpenι W ≫ ModObj.smul (M := T) (X := Z) :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι _ h.range_le)

end DCAG.Toric
