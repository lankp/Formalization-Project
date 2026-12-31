/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Transpose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The transpose of a map of modules under extension of scalars

Let `β : A ⟶ A'` be a homomorphism of commutative rings, `M` an `A`-module and `P` an `A'`-module.
An `A`-linear map `M ⟶ P` has a transpose `A' ⊗_A M ⟶ P`, which is `A'`-linear.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.transposeExtend`: The transpose, under extension of
  scalars along `β`, of an `A`-linear map from `M` to an `A'`-module `P` with its scalars
  restricted.

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.transposeExtend_one_tmul`: The transpose sends `1 ⊗ m`
  to the value of the original map at `m`.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_transposeExtend_comp`: Precomposing with an
  invertible map of `A`-modules leaves the transpose invertible.
-/

@[expose] public section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

variable {A A' : CommRingCat.{u}} (β : A ⟶ A')

/-- The transpose, under extension of scalars along `β`, of an `A`-linear map from `M` to an
`A'`-module `P` with its scalars restricted. -/
noncomputable def transposeExtend {M : ModuleCat.{u} A} {P : ModuleCat.{u} A'}
    (u : M ⟶ (ModuleCat.restrictScalars β.hom).obj P) :
    (ModuleCat.extendScalars β.hom).obj M ⟶ P :=
  ((ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv M P).symm u

/-- The transpose sends `1 ⊗ m` to the value of the original map at `m`. -/
lemma transposeExtend_one_tmul {M : ModuleCat.{u} A} {P : ModuleCat.{u} A'}
    (u : M ⟶ (ModuleCat.restrictScalars β.hom).obj P) (m : M) :
    transposeExtend β u ((1 : A') ⊗ₜ[A, β.hom] m) = u m :=
  congr($(((ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv M P).apply_symm_apply u).hom m)

/-- Precomposing with an invertible map of `A`-modules leaves the transpose invertible. -/
lemma isIso_transposeExtend_comp {M₀ M : ModuleCat.{u} A} {P : ModuleCat.{u} A'}
    (i : M₀ ⟶ M) [IsIso i] (u : M ⟶ (ModuleCat.restrictScalars β.hom).obj P)
    (hu : IsIso (transposeExtend β u)) : IsIso (transposeExtend β (i ≫ u)) := by
  have h : transposeExtend β (i ≫ u) =
      (ModuleCat.extendScalars β.hom).map i ≫ transposeExtend β u :=
    (ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv_naturality_left_symm i u
  have h2 : IsIso ((ModuleCat.extendScalars β.hom).map i) := Functor.map_isIso _ _
  rw [h]
  infer_instance

end DCAG.AlgebraicGeometry.AffineBaseChangeIso
