/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ClosedSubset/DirectedColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Surjective
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Ideals, tensor products and localizations in a directed colimit of rings

Auxiliary results on a directed colimit `A` of commutative rings `A i`, used to descend flatness
along a closed subset to a stage of the colimit.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x uS uM uL uT uA uB uLam

/-! ### Directed colimits after tensoring and localizing -/

/-- The scalar extension of a module along an algebra homomorphism, as a semilinear map. -/
noncomputable def AlgHom.rTensorSemilinear
    {S B C : Type*} [CommSemiring S] [CommSemiring B] [CommSemiring C]
    [Algebra S B] [Algebra S C] (f : B →ₐ[S] C)
    (M : Type*) [AddCommMonoid M] [Module S M] :
    B ⊗[S] M →ₛₗ[f.toRingHom] C ⊗[S] M where
  __ := (f.toLinearMap.rTensor M).toAddHom
  map_smul' b z := by
    induction z with
    | tmul c m => simp [TensorProduct.smul_tmul']
    | add z y hz hy => simp_all

/-- The scalar extension `f.rTensorSemilinear M` sends `b ⊗ₜ m` to `f b ⊗ₜ m`. -/
@[simp]
theorem AlgHom.rTensorSemilinear_tmul
    {S B C : Type*} [CommSemiring S] [CommSemiring B] [CommSemiring C]
    [Algebra S B] [Algebra S C] (f : B →ₐ[S] C)
    (M : Type*) [AddCommMonoid M] [Module S M] (b : B) (m : M) :
    f.rTensorSemilinear M (b ⊗ₜ[S] m) = f b ⊗ₜ[S] m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar extension of a module along an algebra homomorphism is a base change. -/
theorem AlgHom.isBaseChange_rTensorSemilinear
    {S B C : Type*} [CommSemiring S] [CommSemiring B] [CommSemiring C]
    [Algebra S B] [Algebra S C] (f : B →ₐ[S] C)
    (M : Type*) [AddCommMonoid M] [Module S M] :
    letI : Algebra B C := f.toRingHom.toAlgebra
    letI : Module B (C ⊗[S] M) := Module.compHom (C ⊗[S] M) f.toRingHom
    letI : IsScalarTower B C (C ⊗[S] M) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange C
      (⟨(f.rTensorSemilinear M).toAddHom, fun z y => (f.rTensorSemilinear M).map_smul' z y⟩ :
        B ⊗[S] M →ₗ[B] C ⊗[S] M) := by
  let : Algebra B C := f.toRingHom.toAlgebra
  let : Module B (C ⊗[S] M) := Module.compHom (C ⊗[S] M) f.toRingHom
  let : IsScalarTower B C (C ⊗[S] M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower S B C := IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  let : IsScalarTower S B (C ⊗[S] M) := IsScalarTower.to₁₂₄ S B C _
  apply IsBaseChange.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange S B C C M)
  intro z
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange S B C C M)
    (1 ⊗ₜ[B] z) = f.rTensorSemilinear M z
  induction z with
  | tmul b m =>
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      AlgHom.rTensorSemilinear_tmul]
    simp only [Algebra.smul_def, mul_one]
    rfl
  | add z y hz hy => rw [TensorProduct.tmul_add, map_add, hz, hy, map_add]
