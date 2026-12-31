/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/LeftDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Preliminaries.Tags.StacksAttribute

/-!
# Left duals in the category of modules

Let `R` be a commutative ring.  An `R`-module `M` has a left dual `N` in the monoidal category of
`R`-modules if and only if it is finite projective, and then `N` is its linear dual: contraction
with the coevaluation is an isomorphism `Hom_R(M, R) ≅ N` that takes evaluation to evaluation.

## Main definitions

* `ModuleCat.LeftDual.coevaluationContraction`: contraction of a tensor in `M ⊗ N` with a functional
  on `M`.
* `ModuleCat.LeftDual.IsModuleDualPairing`: the two triangle identities, for the coevaluation at `1`
  and the curried evaluation.
* `ModuleCat.LeftDual.identityTensor`: the tensor in `Hom_R(M, R) ⊗ M` that belongs to the identity
  of a finite projective module.
* `ModuleCat.LeftDual.finiteProjectiveExactPairing`: the linear dual of a finite projective module
  is a left dual.

## Main results

* `ModuleCat.LeftDual.finite_projective_and_linearDual_equiv_of_exactPairing`: a module with a left
  dual is finite projective, and the left dual is the linear dual.

## References

* [Stacks Project, Tag 0FNJ](https://stacks.math.columbia.edu/tag/0FNJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TensorProduct

universe u v w

namespace ModuleCat.LeftDual

section Algebra

variable (R : Type u) (M : Type v) (N : Type w) [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The contraction of a tensor in `M ⊗ N` with a functional on `M`. -/
def coevaluationContraction (t : M ⊗[R] N) : Module.Dual R M →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap ∘ₗ LinearMap.applyₗ t ∘ₗ LinearMap.rTensorHom N

/-- The contraction of `t` with `f` is the image of `t` under `f ⊗ id : M ⊗ N ⟶ R ⊗ N ≅ N`. -/
@[simp]
theorem coevaluationContraction_apply (t : M ⊗[R] N) (f : Module.Dual R M) :
    coevaluationContraction R M N t f =
      TensorProduct.lid R N (TensorProduct.map f LinearMap.id t) := rfl

/-- The two triangle identities for a tensor `t` in `M ⊗ N`, the coevaluation at `1`, and a linear
map `ε : N ⟶ Hom_R(M, R)`, the curried evaluation. -/
def IsModuleDualPairing (t : M ⊗[R] N) (ε : N →ₗ[R] Module.Dual R M) : Prop :=
  dualTensorHom R M M (TensorProduct.map ε LinearMap.id (TensorProduct.comm R M N t)) =
      LinearMap.id ∧
    (coevaluationContraction R M N t).comp ε = LinearMap.id

private theorem evaluation_coevaluationContraction (t : M ⊗[R] N) (ε : N →ₗ[R] Module.Dual R M)
    (f : Module.Dual R M) (m : M) :
    ε (coevaluationContraction R M N t f) m =
      f (dualTensorHom R M M
        (TensorProduct.map ε LinearMap.id (TensorProduct.comm R M N t)) m) := by
  induction t using TensorProduct.inductionOn with
  | tmul m' n => simp [mul_comm]
  | add x y hx hy => simp_all

/-- If `t` and `ε` satisfy the triangle identities, then `M` and `N` are finite projective, and
contraction with `t` is an isomorphism `Hom_R(M, R) ≅ N` with inverse `ε`. -/
theorem finite_projective_and_linearDual_equiv_of_isModuleDualPairing
    (t : M ⊗[R] N) (ε : N →ₗ[R] Module.Dual R M) (h : IsModuleDualPairing R M N t ε) :
    Module.Finite R M ∧ Module.Projective R M ∧
      Module.Finite R N ∧ Module.Projective R N ∧
        ∃ e : Module.Dual R M ≃ₗ[R] N,
          e.toLinearMap = coevaluationContraction R M N t ∧
            ∀ (n : N) (m : M), ε n m = e.symm n m := by
  have hx : (1 : M →ₗ[R] M) ∈ (dualTensorHom R M M).range :=
    ⟨_, h.1⟩
  have : Module.Finite R M := Module.Finite.of_one_mem_range_dualTensorHom hx
  have : Module.Projective R M := Module.Projective.of_one_mem_range_dualTensorHom hx
  have hdual (f : Module.Dual R M) : ε (coevaluationContraction R M N t f) = f := by
    ext m
    rw [evaluation_coevaluationContraction, h.1, LinearMap.id_apply]
  let e : Module.Dual R M ≃ₗ[R] N :=
    { coevaluationContraction R M N t with
      invFun := ε
      left_inv := hdual
      right_inv := LinearMap.congr_fun h.2 }
  have : Module.Finite R N := Module.Finite.of_surjective e.toLinearMap e.surjective
  have : Module.Projective R N := .of_split ε e.toLinearMap h.2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, e, rfl, fun _ _ => rfl⟩

end Algebra

section Whisker

variable {R M N : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (ε : N →ₗ[R] Module.Dual R M) (ev : ModuleCat.of R N ⊗ ModuleCat.of R M ⟶ 𝟙_ (ModuleCat R))
  (hev : ev = ModuleCat.ofHom (TensorProduct.lift ε)) (x : M ⊗[R] N)

include hev

/-- The composite `N ⊗ (M ⊗ N) ⟶ (N ⊗ M) ⊗ N ⟶ R ⊗ N` at `n ⊗ x`, for the evaluation that belongs to
`ε`. -/
theorem lift_whiskerRight_associator_inv_tmul (n : N) :
    (ev ▷ ModuleCat.of R N).hom
        ((α_ (ModuleCat.of R N) (ModuleCat.of R M) (ModuleCat.of R N)).inv.hom
          (n ⊗ₜ[R] x)) =
      1 ⊗ₜ[R] coevaluationContraction R M N x (ε n) := by
  subst hev
  induction x using TensorProduct.inductionOn with
  | tmul m n' =>
      change (ε n m) ⊗ₜ[R] n' =
        1 ⊗ₜ[R] coevaluationContraction R M N (m ⊗ₜ[R] n') (ε n)
      simp only [coevaluationContraction_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, TensorProduct.lid_tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
      simp only [coevaluationContraction_apply] at *
      simp only [tmul_add, map_add, hx, hy]

/-- The composite `(M ⊗ N) ⊗ M ⟶ M ⊗ (N ⊗ M) ⟶ M ⊗ R` at `x ⊗ m`, for the evaluation that belongs to
`ε`. -/
theorem lift_whiskerLeft_associator_hom_tmul (m : M) :
    (ModuleCat.of R M ◁ ev).hom
        ((α_ (ModuleCat.of R M) (ModuleCat.of R N) (ModuleCat.of R M)).hom.hom
          (x ⊗ₜ[R] m)) =
      (dualTensorHom R M M
        (TensorProduct.map ε LinearMap.id (TensorProduct.comm R M N x)) m) ⊗ₜ[R] (1 : R) := by
  subst hev
  induction x using TensorProduct.inductionOn with
  | tmul m' n =>
      change m' ⊗ₜ[R] (ε n m) = _
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        dualTensorHom_apply]
      rw [TensorProduct.smul_tmul]
      simp
  | add x y hx hy =>
      simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]

end Whisker

section ExactPairing

variable (R M N : Type u) [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [ExactPairing (ModuleCat.of R M) (ModuleCat.of R N)]

/-- The map `Hom_R(M, R) ⟶ N` to a left dual `N` of `M`: contraction with the coevaluation at `1`.
-/
def linearDualToLeftDual : Module.Dual R M →ₗ[R] N :=
  coevaluationContraction R M N
    ((η_ (ModuleCat.of R M) (ModuleCat.of R N)).hom (1 : R))

/-- The evaluation of an exact pairing as a map to the linear dual. -/
private def pairingToDual : N →ₗ[R] Module.Dual R M :=
  TensorProduct.curry ((ε_ (ModuleCat.of R M) (ModuleCat.of R N)).hom : N ⊗[R] M →ₗ[R] R)

private lemma triangle_M (m : M) :
    dualTensorHom R M M
      (TensorProduct.map (pairingToDual R M N) LinearMap.id
        (TensorProduct.comm R M N
          ((ExactPairing.coevaluation (ModuleCat.of R M) (ModuleCat.of R N)).hom 1))) m = m := by
  let t := (ExactPairing.coevaluation
    (ModuleCat.of R M) (ModuleCat.of R N)).hom (1 : R)
  have h := congrArg (fun f => f.hom ((1 : R) ⊗ₜ[R] m))
    (ExactPairing.evaluation_coevaluation
      (ModuleCat.of R M) (ModuleCat.of R N))
  simp only [ModuleCat.comp_apply] at h
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply] at h
  have ht := lift_whiskerLeft_associator_hom_tmul (pairingToDual R M N)
    (ε_ (ModuleCat.of R M) (ModuleCat.of R N))
    (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) t m
  rw [ht] at h
  simpa using congrArg (TensorProduct.rid R M) h

private lemma triangle_N (n : N) :
    linearDualToLeftDual R M N (pairingToDual R M N n) = n := by
  let t := (ExactPairing.coevaluation
    (ModuleCat.of R M) (ModuleCat.of R N)).hom (1 : R)
  have h := congrArg (fun f => f.hom (n ⊗ₜ[R] (1 : R)))
    (ExactPairing.coevaluation_evaluation
      (ModuleCat.of R M) (ModuleCat.of R N))
  simp only [ModuleCat.comp_apply] at h
  change (TensorProduct.lid R N)
    (TensorProduct.map (pairingToDual R M N n) LinearMap.id t) = n
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply] at h
  have ht := lift_whiskerRight_associator_inv_tmul (pairingToDual R M N)
    (ε_ (ModuleCat.of R M) (ModuleCat.of R N))
    (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) t n
  rw [ht] at h
  simpa using congrArg (TensorProduct.lid R N) h

/-- **Stacks 0FNJ.**  If `N` is a left dual of the `R`-module `M`, then `M` and `N` are finite
projective.  Contraction with the coevaluation is an isomorphism `Hom_R(M, R) ≅ N`, and it takes the
evaluation of `n` at `m` to the value at `m` of the functional of `n`. -/
@[stacks 0FNJ]
theorem finite_projective_and_linearDual_equiv_of_exactPairing :
    Module.Finite R M ∧ Module.Projective R M ∧
      Module.Finite R N ∧ Module.Projective R N ∧
        ∃ e : Module.Dual R M ≃ₗ[R] N,
          e.toLinearMap = linearDualToLeftDual R M N ∧
            ∀ (n : N) (m : M),
              (ε_ (ModuleCat.of R M) (ModuleCat.of R N)).hom (n ⊗ₜ[R] m) = e.symm n m :=
  finite_projective_and_linearDual_equiv_of_isModuleDualPairing R M N
    ((η_ (ModuleCat.of R M) (ModuleCat.of R N)).hom 1) (pairingToDual R M N)
    ⟨LinearMap.ext (triangle_M R M N), LinearMap.ext (triangle_N R M N)⟩

end ExactPairing

section FiniteProjective

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The tensor in `Hom_R(M, R) ⊗ M` that belongs to the identity of a finite projective module `M`.
-/
noncomputable def identityTensor : Module.Dual R M ⊗[R] M :=
  (dualTensorHomEquiv R M M).symm LinearMap.id

/-- The canonical map `Hom_R(M, R) ⊗ M ⟶ Hom_R(M, M)` sends `identityTensor R M` to the identity. -/
@[simp]
theorem dualTensorHom_identityTensor :
    dualTensorHom R M M (identityTensor R M) = LinearMap.id :=
  (dualTensorHomEquiv R M M).apply_symm_apply LinearMap.id

/-- The identity tensor and the evaluation of a finite projective module satisfy the triangle
identities. -/
theorem isModuleDualPairing_of_finite_projective :
    IsModuleDualPairing R M (Module.Dual R M)
      (TensorProduct.comm R _ _ (identityTensor R M)) LinearMap.id :=
  ⟨by simp, LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ by
    simpa using evaluation_coevaluationContraction R M (Module.Dual R M)
      (TensorProduct.comm R _ _ (identityTensor R M)) LinearMap.id f m⟩

end FiniteProjective

/-- The exact pairing that belongs to a tensor and a linear map with the two triangle identities. -/
@[instance_reducible]
def exactPairingOfIsModuleDualPairing (R M N : Type u) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (t : M ⊗[R] N) (ε : N →ₗ[R] Module.Dual R M)
    (h : IsModuleDualPairing R M N t ε) :
    ExactPairing (ModuleCat.of R M) (ModuleCat.of R N) := by
  let η : 𝟙_ (ModuleCat R) ⟶ ModuleCat.of R M ⊗ ModuleCat.of R N :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ t)
  let ev : ModuleCat.of R N ⊗ ModuleCat.of R M ⟶ 𝟙_ (ModuleCat R) :=
    ModuleCat.ofHom (TensorProduct.lift ε)
  have hη (r : R) : η.hom r = r • t := rfl
  refine ⟨η, ev, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro n r
    change (ev ▷ ModuleCat.of R N).hom
      ((α_ (ModuleCat.of R N) (ModuleCat.of R M) (ModuleCat.of R N)).inv.hom
        (n ⊗ₜ[R] η.hom r)) = 1 ⊗ₜ[R] (r • n)
    rw [hη, TensorProduct.tmul_smul, map_smul, map_smul,
      lift_whiskerRight_associator_inv_tmul ε ev rfl]
    change r • (1 ⊗ₜ[R] ((coevaluationContraction R M N t).comp ε) n) = _
    rw [h.2]
    exact (TensorProduct.tmul_smul _ _ _).symm
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r m
    change (ModuleCat.of R M ◁ ev).hom
      ((α_ (ModuleCat.of R M) (ModuleCat.of R N) (ModuleCat.of R M)).hom.hom
        (η.hom r ⊗ₜ[R] m)) = (r • m) ⊗ₜ[R] 1
    rw [hη, ← TensorProduct.smul_tmul', map_smul, map_smul,
      lift_whiskerLeft_associator_hom_tmul ε ev rfl, h.1]
    exact TensorProduct.smul_tmul' _ _ _

section FiniteProjective

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The linear dual of a finite projective module is a left dual. -/
@[instance_reducible, sga "5 IIIB 5.0" "special case"]
noncomputable def finiteProjectiveExactPairing :
    ExactPairing (ModuleCat.of R M) (ModuleCat.of R (Module.Dual R M)) :=
  exactPairingOfIsModuleDualPairing R M (Module.Dual R M)
    (TensorProduct.comm R _ _ (identityTensor R M)) LinearMap.id
    (isModuleDualPairing_of_finite_projective R M)

/-- The evaluation of `finiteProjectiveExactPairing R M` sends `f ⊗ m` to `f m`. -/
@[simp]
theorem finiteProjectiveExactPairing_evaluation (f : Module.Dual R M) (m : M) :
    (@ExactPairing.evaluation _ _ _ _ _ (finiteProjectiveExactPairing R M)).hom
      (f ⊗ₜ[R] m) = f m := rfl

/-- The coevaluation of `finiteProjectiveExactPairing R M` sends `r` to `r` times the identity
tensor, with its two factors exchanged. -/
@[simp]
theorem finiteProjectiveExactPairing_coevaluation (r : R) :
    (@ExactPairing.coevaluation _ _ _ _ _ (finiteProjectiveExactPairing R M)).hom r =
      r • TensorProduct.comm R _ _ (identityTensor R M) := rfl

end FiniteProjective

end ModuleCat.LeftDual
