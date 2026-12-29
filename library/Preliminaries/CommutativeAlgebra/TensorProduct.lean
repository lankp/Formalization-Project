/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Counterexamples/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! ## Tensor product does not preserve exactness -/

@[expose] public section

universe u v v' w

instance ULift.isDomain {R : Type u} [Ring R] [IsDomain R] : IsDomain (ULift.{v, u} R) :=
  ULift.ringEquiv.toMulEquiv.isDomain

instance :
    Nontrivial (TensorProduct (ULift.{u, 0} ℤ) (ULift.{v', 0} ℤ) (ULift.{w, 0} (ZMod 2))) :=
  (TensorProduct.congr (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)
      (LinearEquiv.refl (ULift.{u, 0} ℤ) (ULift.{w, 0} (ZMod 2))) ≪≫ₗ
    TensorProduct.lid (ULift.{u, 0} ℤ) (ULift.{w, 0} (ZMod 2))).toEquiv.nontrivial
