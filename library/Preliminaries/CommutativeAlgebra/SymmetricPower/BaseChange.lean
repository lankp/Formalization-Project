/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/SymmetricPower/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.Localization
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading

/-!
# Base change of symmetric powers

## Main definitions

* `SymPow.symAlgBaseChangeEquiv`: the isomorphism `B ⊗[A] Sym_A(M) ≃ₐ[B] Sym_B(B ⊗[A] M)`.
* `SymPow.baseChangeEquiv`: the isomorphism `B ⊗[A] Symⁿ_A(M) ≃ₗ[B] Symⁿ_B(B ⊗[A] M)`.

## Main results

* `Submodule.baseChange_pow`: the base change of submodules of an algebra commutes with powers.
-/

@[expose] public section

open scoped TensorProduct Pointwise

namespace Submodule

section BaseChangeMul

variable {R S : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring S] [Algebra R S] (p q : Submodule R S)

/-- The base change of a product of submodules of an algebra is the product of the base changes. -/
theorem baseChange_mul : (p * q).baseChange A = p.baseChange A * q.baseChange A := by
  have himg : TensorProduct.mk R A S 1 '' ((p : Set S) * (q : Set S)) =
      TensorProduct.mk R A S 1 '' (p : Set S) * TensorProduct.mk R A S 1 '' (q : Set S) :=
    Set.image_mul (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)
  rw [mul_eq_span_mul_set, baseChange_span, baseChange_eq_span, map_coe, baseChange_eq_span,
    map_coe, span_mul_span, himg]

/-- The base change of the unit submodule is the unit submodule. -/
@[simp]
theorem baseChange_one : (1 : Submodule R S).baseChange A = 1 := by
  rw [one_eq_span, baseChange_span, one_eq_span]
  simp [Algebra.TensorProduct.one_def]

/-- The base change of submodules of an algebra commutes with powers. -/
theorem baseChange_pow (n : ℕ) : (p ^ n).baseChange A = p.baseChange A ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, baseChange_mul, ih, pow_succ]

end BaseChangeMul

end Submodule

/-- `ι (a ⊗ m) = a • ι (1 ⊗ m)` in the symmetric algebra of a base change. -/
private theorem ι_tmul_eq_smul_ι_one_tmul {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {M : Type*} [AddCommGroup M] [Module R M] (a : A) (m : M) :
    SymmetricAlgebra.ι A (A ⊗[R] M) (a ⊗ₜ[R] m) =
      a • SymmetricAlgebra.ι A (A ⊗[R] M) (1 ⊗ₜ[R] m) := by
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

namespace SymPow

variable {A : Type*} [CommRing A] (B : Type*) [CommRing B] [Algebra A B]
  (M : Type*) [AddCommGroup M] [Module A M]

/-- The `A`-algebra structure on `Sym_B(B ⊗[A] M)`. -/
local instance algebraRestrict : Algebra A (SymmetricAlgebra B (B ⊗[A] M)) :=
  Algebra.compHom _ (algebraMap A B)

/-- The scalars `A → B → Sym_B(B ⊗[A] M)` form a tower. -/
local instance towerRestrict :
    @IsScalarTower A B (SymmetricAlgebra B (B ⊗[A] M)) Algebra.toSMul Algebra.toSMul
      Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The `A`-linear map `M → Sym_B(B ⊗[A] M)`, `m ↦ 1 ⊗ m`. -/
noncomputable def toSymBaseChange : M →ₗ[A] SymmetricAlgebra B (B ⊗[A] M) where
  toFun m := SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] m)
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' a x := by
    change SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] (a • x)) =
      algebraMap A B a • SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] x)
    rw [← map_smul]
    congr 1
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      Algebra.algebraMap_eq_smul_one]

/-- `SymPow.toSymBaseChange B M m = ι (1 ⊗ m)`. -/
@[simp]
theorem toSymBaseChange_apply (m : M) :
    toSymBaseChange B M m = SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] m) := rfl

/-- The map `B ⊗[A] Sym_A(M) → Sym_B(B ⊗[A] M)`. -/
noncomputable def symAlgBaseChangeHom :
    B ⊗[A] SymmetricAlgebra A M →ₐ[B] SymmetricAlgebra B (B ⊗[A] M) :=
  Algebra.TensorProduct.liftEquivRight A B (SymmetricAlgebra A M)
    (SymmetricAlgebra B (B ⊗[A] M)) (SymmetricAlgebra.lift (toSymBaseChange B M))

/-- The map `SymPow.symAlgBaseChangeHom` sends `b ⊗ x` to `b` times the image of `x`. -/
@[simp]
theorem symAlgBaseChangeHom_tmul (b : B) (x : SymmetricAlgebra A M) :
    symAlgBaseChangeHom B M (b ⊗ₜ[A] x) =
      algebraMap B (SymmetricAlgebra B (B ⊗[A] M)) b *
        SymmetricAlgebra.lift (toSymBaseChange B M) x := rfl

/-- The map `Sym_B(B ⊗[A] M) → B ⊗[A] Sym_A(M)`. -/
noncomputable def symAlgBaseChangeInv :
    SymmetricAlgebra B (B ⊗[A] M) →ₐ[B] B ⊗[A] SymmetricAlgebra A M :=
  SymmetricAlgebra.lift (LinearMap.baseChange B (SymmetricAlgebra.ι A M))

/-- The map `SymPow.symAlgBaseChangeInv` on generators. -/
@[simp]
theorem symAlgBaseChangeInv_ι (x : B ⊗[A] M) :
    symAlgBaseChangeInv B M (SymmetricAlgebra.ι B (B ⊗[A] M) x) =
      LinearMap.baseChange B (SymmetricAlgebra.ι A M) x :=
  SymmetricAlgebra.lift_ι_apply _ x

/-- The map `SymPow.symAlgBaseChangeInv` is a left inverse on `Sym_A(M)`. -/
theorem symAlgBaseChangeInv_lift (x : SymmetricAlgebra A M) :
    symAlgBaseChangeInv B M (SymmetricAlgebra.lift (toSymBaseChange B M) x) = 1 ⊗ₜ[A] x := by
  have key : ((symAlgBaseChangeInv B M).restrictScalars A).comp
      (SymmetricAlgebra.lift (toSymBaseChange B M)) =
      (Algebra.TensorProduct.includeRight :
        SymmetricAlgebra A M →ₐ[A] B ⊗[A] SymmetricAlgebra A M) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
    change symAlgBaseChangeInv B M (SymmetricAlgebra.lift (toSymBaseChange B M)
      (SymmetricAlgebra.ι A M m)) = 1 ⊗ₜ[A] SymmetricAlgebra.ι A M m
    rw [SymmetricAlgebra.lift_ι_apply, toSymBaseChange_apply, symAlgBaseChangeInv_ι,
      LinearMap.baseChange_tmul]
  exact DFunLike.congr_fun key x

/-- The isomorphism `B ⊗[A] Sym_A(M) ≃ₐ[B] Sym_B(B ⊗[A] M)`. -/
noncomputable def symAlgBaseChangeEquiv :
    B ⊗[A] SymmetricAlgebra A M ≃ₐ[B] SymmetricAlgebra B (B ⊗[A] M) :=
  AlgEquiv.ofAlgHom (symAlgBaseChangeHom B M) (symAlgBaseChangeInv B M)
    (by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
      change symAlgBaseChangeHom B M (symAlgBaseChangeInv B M
        (SymmetricAlgebra.ι B (B ⊗[A] M) x)) = SymmetricAlgebra.ι B (B ⊗[A] M) x
      induction x with
      | tmul b m =>
          rw [symAlgBaseChangeInv_ι, LinearMap.baseChange_tmul, symAlgBaseChangeHom_tmul,
            SymmetricAlgebra.lift_ι_apply, toSymBaseChange_apply, ← Algebra.smul_def,
            ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy])
    (by
      refine Algebra.TensorProduct.ext' fun b x ↦ ?_
      change symAlgBaseChangeInv B M (symAlgBaseChangeHom B M (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
      rw [symAlgBaseChangeHom_tmul, map_mul, AlgHom.commutes, symAlgBaseChangeInv_lift]
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul])

/-- The isomorphism `SymPow.symAlgBaseChangeEquiv` is given by `SymPow.symAlgBaseChangeHom`. -/
@[simp]
theorem symAlgBaseChangeEquiv_apply (x : B ⊗[A] SymmetricAlgebra A M) :
    symAlgBaseChangeEquiv B M x = symAlgBaseChangeHom B M x := rfl

/-- The isomorphism `SymPow.symAlgBaseChangeEquiv` sends `1 ⊗ ι m` to `ι (1 ⊗ m)`. -/
theorem symAlgBaseChangeEquiv_one_tmul_ι (m : M) :
    symAlgBaseChangeEquiv B M (1 ⊗ₜ[A] SymmetricAlgebra.ι A M m) =
      SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] m) := by
  simp

/-- The part of degree one of `Sym_B(B ⊗[A] M)` is spanned by the image of `M`. -/
theorem span_range_ι_one_tmul :
    Submodule.span B
        (Set.range fun m : M ↦ SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] m)) =
      LinearMap.range (SymmetricAlgebra.ι B (B ⊗[A] M)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨m, rfl⟩
    exact LinearMap.mem_range_self _ _
  · rintro _ ⟨x, rfl⟩
    induction x with
    | tmul b m =>
        rw [ι_tmul_eq_smul_ι_one_tmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy

/-- The isomorphism `SymPow.symAlgBaseChangeEquiv` respects the parts of degree one. -/
theorem map_symAlgBaseChangeEquiv_baseChange_one :
    Submodule.map (symAlgBaseChangeEquiv B M).toAlgHom.toLinearMap
        ((LinearMap.range (SymmetricAlgebra.ι A M)).baseChange B) =
      LinearMap.range (SymmetricAlgebra.ι B (B ⊗[A] M)) := by
  have hr : LinearMap.range (SymmetricAlgebra.ι A M) =
      Submodule.span A (Set.range (SymmetricAlgebra.ι A M)) :=
    le_antisymm (fun _ ⟨m, hm⟩ ↦ hm ▸ Submodule.subset_span ⟨m, rfl⟩)
      (Submodule.span_le.2 fun _ ⟨m, hm⟩ ↦ hm ▸ LinearMap.mem_range_self _ m)
  have hset : (symAlgBaseChangeEquiv B M).toAlgHom.toLinearMap ''
        (TensorProduct.mk A B (SymmetricAlgebra A M) 1 ''
          Set.range (SymmetricAlgebra.ι A M)) =
      Set.range fun m : M ↦ SymmetricAlgebra.ι B (B ⊗[A] M) (1 ⊗ₜ[A] m) := by
    rw [← Set.range_comp, ← Set.range_comp]
    refine congrArg Set.range (funext fun m ↦ ?_)
    change symAlgBaseChangeEquiv B M (1 ⊗ₜ[A] SymmetricAlgebra.ι A M m) = _
    rw [symAlgBaseChangeEquiv_apply, symAlgBaseChangeHom_tmul, map_one, one_mul,
      SymmetricAlgebra.lift_ι_apply, toSymBaseChange_apply]
  rw [hr, Submodule.baseChange_span, Submodule.map_span, hset, span_range_ι_one_tmul]

/-- The isomorphism `SymPow.symAlgBaseChangeEquiv` respects the parts of degree `n`. -/
theorem map_symAlgBaseChangeEquiv_baseChange (n : ℕ) :
    Submodule.map (symAlgBaseChangeEquiv B M).toAlgHom.toLinearMap
        ((symmetricPower n A M).baseChange B) = symmetricPower n B (B ⊗[A] M) := by
  rw [symmetricPower, symmetricPower, Submodule.baseChange_pow, Submodule.map_pow,
    map_symAlgBaseChangeEquiv_baseChange_one]

/-- The isomorphism `B ⊗[A] Symⁿ_A(M) ≃ₗ[B] Symⁿ_B(B ⊗[A] M)`. -/
noncomputable def baseChangeEquiv (n : ℕ) :
    B ⊗[A] symmetricPower n A M ≃ₗ[B] symmetricPower n B (B ⊗[A] M) :=
  (LinearEquiv.ofBijective ((symmetricPower n A M).toBaseChange B)
      (DirectSum.toBaseChange_bijective (fun k ↦ symmetricPower k A M) n)).trans
    ((((symmetricPower n A M).baseChange B).equivMapOfInjective
        (symAlgBaseChangeEquiv B M).toAlgHom.toLinearMap
        (symAlgBaseChangeEquiv B M).injective).trans
      (LinearEquiv.ofEq _ _ (map_symAlgBaseChangeEquiv_baseChange B M n)))

/-- The isomorphism `SymPow.baseChangeEquiv` is the restriction of `SymPow.symAlgBaseChangeHom`. -/
@[simp]
theorem baseChangeEquiv_tmul (n : ℕ) (b : B) (x : symmetricPower n A M) :
    (baseChangeEquiv B M n (b ⊗ₜ[A] x) : SymmetricAlgebra B (B ⊗[A] M)) =
      symAlgBaseChangeHom B M (b ⊗ₜ[A] (x : SymmetricAlgebra A M)) := rfl

end SymPow
