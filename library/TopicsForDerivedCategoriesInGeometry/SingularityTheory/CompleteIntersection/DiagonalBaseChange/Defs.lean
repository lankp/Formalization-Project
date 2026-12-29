/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Extension.Basic
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalAction.Defs

/-!
# The base change of the diagonal bimodule along a surjection: definitions

Let `k` be a commutative ring, `R` a commutative `k`-algebra and `A → R` a surjection of
`k`-algebras, given as an extension `P : Algebra.Extension k R` with `A = P.Ring`.  This file
defines the object
$$\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$$
of `D(R ⊗[k] R)` of [Lan26l, Remark 4.3], where `A` is the diagonal bimodule.

## Main definitions

In the namespace `DCAG.CompleteIntersection`:

* `diagonalRestrict`: an `R`-module as a diagonal bimodule, in degree `0` of `D(R ⊗[k] R)`.
* `tensorRestrict`: restriction of scalars along `S ⊗[k] S → R ⊗[k] R`, for `S → R`.
* `extensionTensorMap`: the homomorphism `A ⊗[k] A → R ⊗[k] R`.
* `diagonalBaseChange`: the object $\mathcal T_{R/A}$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section Diagonal

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- An `R`-module, seen as a module over `R ⊗[k] R` through the multiplication `R ⊗[k] R → R`,
in degree `0` of the derived category `D(R ⊗[k] R)`. -/
def diagonalRestrict : ModuleCat.{u} R ⥤ DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.lmul' k (S := R)).toRingHom ⋙
    DerivedCategory.singleFunctor _ 0

end Diagonal

section Restrict

variable (k S R : Type u) [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]

/-- Restriction of scalars along `q ⊗ q : S ⊗[k] S → R ⊗[k] R`, for a homomorphism `q : S → R`
of `k`-algebras.  This is an abbreviation, so that the instances for restriction of scalars
apply. -/
abbrev tensorRestrict : ModuleCat.{u} (R ⊗[k] R) ⥤ ModuleCat.{u} (S ⊗[k] S) :=
  restrictScalars.{u, u, u} (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S R)
    (IsScalarTower.toAlgHom k S R)).toRingHom

end Restrict

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The homomorphism `A ⊗[k] A → R ⊗[k] R` induced by an extension `A → R` of `k`-algebras. -/
def extensionTensorMap : P.Ring ⊗[k] P.Ring →+* R ⊗[k] R :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P.Ring R)
    (IsScalarTower.toAlgHom k P.Ring R)).toRingHom

/-- **Remark 4.3** (`rmk:bar_notation`), the definition of $\mathcal T_{R/A}$: the object
$\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$ of `D(R ⊗[k] R)`, that is
the derived extension of scalars along `A ⊗[k] A → R ⊗[k] R` of the diagonal bimodule `A`.

Source statement: "Let $A\to R$ be a surjection of finite type $k$-algebras.  Denote the kernel of
$A\to R$ by $I$.  Define $\mathcal{T}_{R/A}:=(R\otimes_k R)\otimes_{A\otimes_k A}^{\mathbf{L}}A$ in
$D(R\otimes_k R)$ where $A$ is the diagonal $A$-bimodule."

Here `k` is any commutative ring, and no finiteness is assumed. -/
@[paper Lan26l "rmk:bar_notation" "(definition)"]
def diagonalBaseChange : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).functor.obj (diagonal k P.Ring)

end DCAG.CompleteIntersection
