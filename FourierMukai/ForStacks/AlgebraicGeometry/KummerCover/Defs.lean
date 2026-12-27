/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Kummer covers of affine schemes

## Main definitions

* `AlgebraicGeometry.kummerCover`: the morphism from the spectrum of a Kummer algebra to that of the
  base.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.20.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The morphism $U \to Y_1$ of [Lan26m, Lemma 9.20], from the spectrum of the Kummer algebra
$B[t_i]/(t_i^w - a_i)$ to the spectrum of `B`.  The unit $u$ of the print is one of the $a_i$. -/
noncomputable def kummerCover {B ι : Type u} [CommRing B] (a : ι → B) (w : ℕ) :
    Spec (.of (KummerAlgebra a w)) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (KummerAlgebra a w)))

end AlgebraicGeometry
