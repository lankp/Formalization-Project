/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Homology.DerivedCategory.DerivedTensorProduct
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Koszul objects as derived tensor products

Let `R` be a commutative ring.  For `y ∈ R` the object `K(y)` of `D(R)` is the mapping cone of
`y : R ⟶ R`, with the morphisms `ι(y) : R ⟶ K(y)` and `π(y) : K(y)[-1] ⟶ R` of the triangle of the
cone and of its inverse rotation.  For `x₁, …, x_q ∈ R` the derived tensor products
`K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` and `K(x₁)[-1] ⊗^L ⋯ ⊗^L K(x_q)[-1]` come with the tensor products `ι` and
`π` of these morphisms.  All are defined by recursion on the list `[x₁, …, x_q]`.

## Main definitions

* `DerivedCategory.Koszul.coneTriangle`: the triangle `R ⟶ R ⟶ K(y) ⟶ R[1]`.
* `DerivedCategory.Koszul.cone`, `coneι`, `coneπ`: `K(y)`, `ι(y)` and `π(y)`.
* `DerivedCategory.Koszul.obj`, `dualObj`: the derived tensor products of the `K(x_i)` and of the
  `K(x_i)[-1]`.
* `DerivedCategory.Koszul.ι`, `π`: the tensor products of the `ι(x_i)` and of the `π(x_i)`.

## References

* [Lan26m] P. Lank, §2.5, before Lemma 2.16.
* [Stacks] The Stacks Project, Tags 014S, 0145 and 0621.

## Tags

Koszul complex, mapping cone, derived tensor product
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory.DerivedTensor

namespace DerivedCategory.Koszul

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The distinguished triangle `R ⟶ R ⟶ K(y) ⟶ R[1]` of the mapping cone of `y : R ⟶ R`. -/
def coneTriangle (y : R) : Triangle (DerivedCategory (ModuleCat.{u} R)) :=
  Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map (y • 𝟙 (ModuleCat.of R R))))

/-- The object `K(y)`: the mapping cone of `y : R ⟶ R`, with `R` in degrees `-1` and `0`. -/
def cone (y : R) : DerivedCategory (ModuleCat.{u} R) :=
  (coneTriangle y).obj₃

/-- The morphism `ι(y) : R ⟶ K(y)`, the inclusion into the mapping cone. -/
def coneι (y : R) : 𝟙_ (DerivedCategory (ModuleCat.{u} R)) ⟶ cone y :=
  (unitIso R).hom ≫ (coneTriangle y).mor₂

/-- The morphism `π(y) : K(y)[-1] ⟶ R`, the first morphism of the inversely rotated triangle of the
mapping cone. -/
def coneπ (y : R) : (cone y)⟦(-1 : ℤ)⟧ ⟶ 𝟙_ (DerivedCategory (ModuleCat.{u} R)) :=
  (coneTriangle y).invRotate.mor₁ ≫ (unitIso R).inv

/-- The object `K(x₁) ⊗^L ⋯ ⊗^L K(x_q)`; it is `R` for the empty sequence. -/
def obj : List R → DerivedCategory (ModuleCat.{u} R)
  | [] => 𝟙_ _
  | y :: x => cone y ⊗ obj x

/-- The object `K(x₁)[-1] ⊗^L ⋯ ⊗^L K(x_q)[-1]`; it is `R` for the empty sequence. -/
def dualObj : List R → DerivedCategory (ModuleCat.{u} R)
  | [] => 𝟙_ _
  | y :: x => (cone y)⟦(-1 : ℤ)⟧ ⊗ dualObj x

/-- The morphism `ι : R ⟶ K(x₁) ⊗^L ⋯ ⊗^L K(x_q)`, the tensor product of the `ι(x_i)`. -/
def ι : (x : List R) → (𝟙_ (DerivedCategory (ModuleCat.{u} R)) ⟶ obj x)
  | [] => 𝟙 _
  | y :: x => (λ_ _).inv ≫ (coneι y ⊗ₘ ι x)

/-- The morphism `π : K(x₁)[-1] ⊗^L ⋯ ⊗^L K(x_q)[-1] ⟶ R`, the tensor product of the `π(x_i)`. -/
def π : (x : List R) → (dualObj x ⟶ 𝟙_ (DerivedCategory (ModuleCat.{u} R)))
  | [] => 𝟙 _
  | y :: x => (coneπ y ⊗ₘ π x) ≫ (λ_ _).hom

end DerivedCategory.Koszul
