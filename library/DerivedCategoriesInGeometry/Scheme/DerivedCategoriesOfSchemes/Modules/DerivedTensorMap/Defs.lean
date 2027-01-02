/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition

/-!
# Derived tensor products of morphisms on schemes

## Main definitions

* `AlgebraicGeometry.dtenMap`: the morphism $a \otimes^{\mathbf L} b$.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedTensor)
open CategoryTheory
open DCAG.DerivedTensor.RingedSite
open scoped CategoryTheory.Prod MonoidalCategory

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {V W : Scheme.{u}}

/-- The morphism $a \otimes^{\mathbf L} b \colon A \otimes^{\mathbf L} B \to
A' \otimes^{\mathbf L} B'$ of derived tensor products which $a \colon A \to A'$ and
$b \colon B \to B'$ induce. -/
noncomputable def dtenMap {A A' B B' : DerivedCategory W.Modules} (a : A ⟶ A') (b : B ⟶ B') :
    ((derivedTensor W).flip.obj B).obj A ⟶ ((derivedTensor W).flip.obj B').obj A' :=
  (Functor.uncurry.obj (derivedTensorProductFunctor W.toRingedSpace.sheaf)).map (a ×ₘ b)

end AlgebraicGeometry
