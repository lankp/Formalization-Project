/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/AlgebraCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Module.CocycleCriterion
public import SchemeTheory.Descent.Modules.FaithfullyFlatAlgebraDescent

/-!
# The cocycle condition for descent data of algebras

Let `A` be an `R`-algebra, `B` an `A`-algebra and `τ : B ⊗[R] A ≃ A ⊗[R] B` an isomorphism over
`A ⊗[R] A`. Put `σ b = τ (b ⊗ 1)`.

## Main definitions

* `ModuleCat.algebraUnitTransition`: the linear map `σ`.

## Main results

* `ModuleCat.cocycle_algebraTransition_of_unitCoassoc`: if `(id ⊗ σ) (σ b) = (id ⊗ (1 ⊗ ·)) (σ b)`
  for all `b`, then `τ` satisfies the cocycle condition.
* `ModuleCat.bijective_productMap_descentInvariants_of_unitCoassoc`: if moreover `A` is faithfully
  flat over `R`, then `B` is the base change of its subalgebra of invariants.

## References

* [Stacks Project, Tag 023G](https://stacks.math.columbia.edu/tag/023G)
* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace ModuleCat

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (B : Type u) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The linear map `σ : B → A ⊗[R] B`, `b ↦ τ (b ⊗ 1)`. -/
def algebraUnitTransition (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B)) : B →ₗ[R] (A ⊗[R] B) :=
  τ.toLinearMap ∘ₗ ((TensorProduct.mk R B A).flip 1)

omit [Algebra A B] [IsScalarTower R A B] in
/-- The value of `algebraUnitTransition` at `b` is `τ (b ⊗ 1)`. -/
@[simp]
lemma algebraUnitTransition_apply (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B)) (b : B) :
    algebraUnitTransition R A B τ b = τ (b ⊗ₜ[R] (1 : A)) := rfl

variable (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)

/-- The map `unitTransition` of the descent datum of modules is `algebraUnitTransition`. -/
lemma unitTransition_algebraTransition (n : restrictModule R A (ModuleCat.of A B)) :
    unitTransition R A (ModuleCat.of A B) (algebraTransition R A B τ hτ) n
      = (algebraTargetEquiv R A B).symm (algebraUnitTransition R A B τ (show B from n)) := rfl

/-- The same for the maps tensored with `A`. -/
lemma lTensor_unitTransition_symm (u : A ⊗[R] B) :
    LinearMap.lTensor A (unitTransition R A (ModuleCat.of A B) (algebraTransition R A B τ hτ))
        ((algebraTargetEquiv R A B).symm u)
      = (TensorProduct.congr (LinearEquiv.refl R A) (algebraTargetEquiv R A B).symm)
          (LinearMap.lTensor A (algebraUnitTransition R A B τ) u) := by
  induction u with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x b =>
    rw [algebraTargetEquiv_symm_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, unitTransition_algebraTransition]

omit hτ in
/-- The same for the map `b ↦ 1 ⊗ b`. -/
lemma lTensor_mk_symm (u : A ⊗[R] B) :
    LinearMap.lTensor A
        (TensorProduct.mk R A (restrictModule R A (ModuleCat.of A B)) 1)
        ((algebraTargetEquiv R A B).symm u)
      = (TensorProduct.congr (LinearEquiv.refl R A) (algebraTargetEquiv R A B).symm)
          (LinearMap.lTensor A (TensorProduct.mk R A B 1) u) := by
  induction u with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x b =>
    rw [algebraTargetEquiv_symm_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    congr 1

/-- If `(id ⊗ σ) (σ b) = (id ⊗ (1 ⊗ ·)) (σ b)` for all `b`, then `τ` satisfies the cocycle condition
of `DescentData`. -/
theorem cocycle_algebraTransition_of_unitCoassoc
    (hkey : ∀ b : B, LinearMap.lTensor A (algebraUnitTransition R A B τ)
        (algebraUnitTransition R A B τ b)
      = LinearMap.lTensor A (TensorProduct.mk R A B 1) (algebraUnitTransition R A B τ b)) :
    (transition12 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)).comp
        (transition01 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ))
      = transition02 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ) := by
  refine cocycle_of_unitTransition R A _ _ (fun n ↦ ?_)
  rw [unitTransition_algebraTransition R A B τ hτ n, lTensor_unitTransition_symm,
    lTensor_mk_symm, hkey]

include hτ in
/-- Let `A` be faithfully flat over `R` and `τ` an isomorphism over `A ⊗[R] A` with
`(id ⊗ σ) (σ b) = (id ⊗ (1 ⊗ ·)) (σ b)` for all `b`. Then `A ⊗[R] C → B` is bijective for the
`R`-subalgebra `C` of invariants. -/
theorem bijective_productMap_descentInvariants_of_unitCoassoc [Module.FaithfullyFlat R A]
    (hkey : ∀ b : B, LinearMap.lTensor A (algebraUnitTransition R A B τ)
        (algebraUnitTransition R A B τ b)
      = LinearMap.lTensor A (TensorProduct.mk R A B 1) (algebraUnitTransition R A B τ b)) :
    Function.Bijective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R A B) (descentInvariants R A B τ).val) :=
  bijective_productMap_descentInvariants R A B τ hτ
    (cocycle_algebraTransition_of_unitCoassoc R A B τ hτ hkey)

end ModuleCat
