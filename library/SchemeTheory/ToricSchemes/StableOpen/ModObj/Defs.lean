/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.RestrictAction.Defs
public import SchemeTheory.ToricSchemes.StableOpen.Smul

/-!
# The restriction of an action to a stable open subscheme

## Main definitions

* `DCAG.Toric.IsStable.modObj`: the restricted action.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

/-- The restricted action of `T` on a stable open subscheme.  A morphism `g` from it to a scheme
with an action of `T` is equivariant if it satisfies `IsModHom T g`. -/
@[implicit_reducible]
noncomputable def IsStable.modObj {W : Z.left.Opens} (h : IsStable T W) :
    ModObj T (overOpen W) :=
  ModObj.restrict (overOpenι W) h.smul h.smul_comp_overOpenι

end DCAG.Toric
