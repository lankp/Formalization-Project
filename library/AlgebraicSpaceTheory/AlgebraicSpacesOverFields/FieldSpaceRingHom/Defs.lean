/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs

/-!
# The homomorphism of fields of a morphism between their spectra

A morphism `Spec L ⟶ Spec k` of algebraic spaces over a base, for fields `k` and `L`, is given by a
homomorphism `k →+* L`.

## Main definitions

* `DCAG.AlgebraicSpace.fieldSpaceRingHom`: the homomorphism of fields.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k L : Type u} [Field k]
  [Field L] {hk : B.Contains (Spec (.of k))} {hL : B.Contains (Spec (.of L))}
  {σ : Spec (.of k) ⟶ S} {τ : Spec (.of L) ⟶ S}

/-- The homomorphism of fields `k →+* L` of a morphism `Spec L ⟶ Spec k` of algebraic spaces. -/
def fieldSpaceRingHom (g : fieldSpace hS hL τ ⟶ fieldSpace hS hk σ) : k →+* L :=
  (Spec.preimage ((BigFppfOver.toScheme B S hS).map (Yoneda.fullyFaithful.preimage g.hom))).hom

end DCAG.AlgebraicSpace
