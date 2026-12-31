/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.StableOpen.Defs

/-!
# Toric varieties which share an open subscheme

## Main definitions

* `DCAG.Toric.liftOverOpen`: the factorization of a morphism over $k$ through an open
  subscheme which contains its image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z Z' : Over (Spec (.of k))}

/-- A morphism over $k$ whose image is contained in the open subscheme $W$, as a morphism to $W$. -/
noncomputable def liftOverOpen (i : T ⟶ Z) (W : Z.left.Opens) (h : Set.range i.left ⊆ W) :
    T ⟶ overOpen W :=
  Over.homMk (IsOpenImmersion.lift W.ι i.left (by rwa [Scheme.Opens.range_ι])) (by
    change _ ≫ W.ι ≫ Z.hom = _
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w i)

end DCAG.Toric
