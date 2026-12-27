/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Koszul.ScalarMultiplication
public import Mathlib.CategoryTheory.Center.Linear

/-!
# The derived category of an algebraic space over an affine scheme as a linear category

Let `R` be the ring of global functions of an affine scheme and let `f : Y ⟶ Spec R` be a morphism
from an algebraic space.  The endomorphisms `r • 𝟙` of the objects of `D(Y)`, for `r ∈ R`, are
natural.  Hence the groups of morphisms of `D(Y)` are `R`-modules, and composition is `R`-bilinear.

## Main definitions

* `FourierMukai.DirectImageLocalization.mulRingHom`: the ring homomorphism from `R` to the center of
  `D(Y)`.
* `FourierMukai.DirectImageLocalization.linear`: the `R`-linear structure on `D(Y)`.

## References

* [Lan26m] P. Lank, §2.4, before Lemma 2.15.

## Tags

linear category, center, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Affine.space U)

/-- The ring homomorphism from `R` to the center of `D(Y)` that sends `r` to multiplication by
`r`. -/
def mulRingHom : Γ((toScheme B S hS).obj U, ⊤) →+* CatCenter (D B S hS Y) where
  toFun r := .of (mulNatTrans f r)
  map_one' := by rw [mulNatTrans_one]; rfl
  map_mul' r s := by rw [mul_comm, mulNatTrans_mul]; rfl
  map_zero' := by
    have h := mulNatTrans_add f 0 0
    rw [add_zero, left_eq_add] at h
    rw [h]; rfl
  map_add' r s := by rw [mulNatTrans_add]; rfl

/-- The `R`-linear structure on `D(Y)`, for a morphism `f : Y ⟶ Spec R`.  It is not an instance,
since it depends on `f`. -/
@[instance_reducible]
def linear : Linear Γ((toScheme B S hS).obj U, ⊤) (D B S hS Y) :=
  Linear.ofRingMorphism (mulRingHom f)

end FourierMukai.DirectImageLocalization
