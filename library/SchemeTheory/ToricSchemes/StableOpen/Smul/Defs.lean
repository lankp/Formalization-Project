/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.StableOpen.Basic

/-!
# The restriction of an action to a stable open subscheme, as a morphism

## Main definitions

* `DCAG.Toric.IsStable.smul`: the restricted action, as a morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

/-- The restriction of the action of `T` to a stable open subscheme, as a morphism. -/
noncomputable def IsStable.smul {W : Z.left.Opens} (h : IsStable T W) :
    T ⊗ overOpen W ⟶ overOpen W :=
  Over.homMk (IsOpenImmersion.lift W.ι _ h.range_le) (by
    change IsOpenImmersion.lift W.ι _ h.range_le ≫ W.ι ≫ Z.hom = _
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w (T ◁ overOpenι W ≫ ModObj.smul (M := T) (X := Z)))

end DCAG.Toric
