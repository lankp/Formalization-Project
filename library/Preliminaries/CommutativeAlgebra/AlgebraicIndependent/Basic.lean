/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/AlgebraicIndependent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # Algebraic independence -/

@[expose] public section

/-- The image of an algebraically independent set under an injective `R`-algebra
homomorphism is algebraically independent. -/
theorem AlgebraicIndepOn.image
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {s : Set A}
    (hs : AlgebraicIndepOn R id s) {f : A →ₐ[R] B} (hf : Function.Injective f) :
    AlgebraicIndepOn R id (f '' s) :=
  AlgebraicIndependent.image <| hs.map' hf
