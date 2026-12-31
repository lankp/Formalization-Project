/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/FaithfullyFlatAlgebraDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.FaithfullyFlatEffectiveDescent

/-!
# Faithfully flat descent for algebras

Let `A` be an `R`-algebra and `B` an `A`-algebra. A descent datum on `B` is an isomorphism
`τ : B ⊗[R] A ≃ A ⊗[R] B` of `A ⊗[R] A`-algebras that satisfies the cocycle condition.

## Main definitions

* `ModuleCat.algebraTransition`: `τ` as an isomorphism of `A ⊗[R] A`-modules.
* `ModuleCat.descentDataOfAlgebra`: the descent datum of modules.
* `ModuleCat.descentInvariants`: the `R`-subalgebra of the `b` with `τ (b ⊗ 1) = 1 ⊗ b`.

## Main results

* `ModuleCat.bijective_productMap_descentInvariants`: if `A` is faithfully flat over `R`, then `B`
  is the base change of its subalgebra of invariants.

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

/-- The identity of `B`, from `B` as an `A`-module restricted to `R` to `B` as an `R`-algebra. -/
def restrictModuleAlgebraEquiv :
    (restrictModule R A (ModuleCat.of A B)) ≃ₗ[R] B where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := IsScalarTower.algebraMap_smul A r (show B from x)
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `restrictModuleAlgebraEquiv` is the identity on elements. -/
@[simp]
lemma restrictModuleAlgebraEquiv_apply (x : restrictModule R A (ModuleCat.of A B)) :
    restrictModuleAlgebraEquiv R A B x = show B from x := rfl

/-- The inverse of `restrictModuleAlgebraEquiv` is the identity on elements. -/
@[simp]
lemma restrictModuleAlgebraEquiv_symm_apply (x : B) :
    (restrictModuleAlgebraEquiv R A B).symm x = show restrictModule R A (ModuleCat.of A B) from x :=
  rfl

/-- The source of the isomorphism of a descent datum on `B` is `B ⊗[R] A`. -/
def algebraSourceEquiv :
    (restrictModule R A (ModuleCat.of A B) ⊗[R] A) ≃ₗ[R] (B ⊗[R] A) :=
  TensorProduct.congr (restrictModuleAlgebraEquiv R A B) (LinearEquiv.refl R A)

/-- The target of the isomorphism of a descent datum on `B` is `A ⊗[R] B`. -/
def algebraTargetEquiv :
    (A ⊗[R] restrictModule R A (ModuleCat.of A B)) ≃ₗ[R] (A ⊗[R] B) :=
  TensorProduct.congr (LinearEquiv.refl R A) (restrictModuleAlgebraEquiv R A B)

/-- The map `algebraSourceEquiv` sends `x ⊗ a` to `x ⊗ a`. -/
@[simp]
lemma algebraSourceEquiv_tmul (x : restrictModule R A (ModuleCat.of A B)) (a : A) :
    algebraSourceEquiv R A B (x ⊗ₜ[R] a) = (show B from x) ⊗ₜ[R] a := rfl

/-- The inverse of `algebraSourceEquiv` sends `x ⊗ a` to `x ⊗ a`. -/
@[simp]
lemma algebraSourceEquiv_symm_tmul (x : B) (a : A) :
    (algebraSourceEquiv R A B).symm (x ⊗ₜ[R] a) =
      (show restrictModule R A (ModuleCat.of A B) from x) ⊗ₜ[R] a := rfl

/-- The map `algebraTargetEquiv` sends `a ⊗ x` to `a ⊗ x`. -/
@[simp]
lemma algebraTargetEquiv_tmul (a : A) (x : restrictModule R A (ModuleCat.of A B)) :
    algebraTargetEquiv R A B (a ⊗ₜ[R] x) = a ⊗ₜ[R] (show B from x) := rfl

/-- The inverse of `algebraTargetEquiv` sends `a ⊗ x` to `a ⊗ x`. -/
@[simp]
lemma algebraTargetEquiv_symm_tmul (a : A) (x : B) :
    (algebraTargetEquiv R A B).symm (a ⊗ₜ[R] x) =
      a ⊗ₜ[R] (show restrictModule R A (ModuleCat.of A B) from x) := rfl

/-! ### The action of the tensor square of the algebra -/

/-- The element `a ⊗ b` acts on `B ⊗[R] A` as multiplication by `a ⊗ b`. -/
lemma algebraSourceEquiv_smul (a b : A)
    (x : restrictModule R A (ModuleCat.of A B) ⊗[R] A) :
    algebraSourceEquiv R A B ((a ⊗ₜ[R] b) • x) =
      (algebraMap A B a ⊗ₜ[R] b) * algebraSourceEquiv R A B x := by
  induction x with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | tmul n c =>
    rw [sourceTensor_smul_tmul, algebraSourceEquiv_tmul, algebraSourceEquiv_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (· ⊗ₜ[R] (b * c))
      (Algebra.smul_def a (show B from n))

/-- The element `a ⊗ b` acts on `A ⊗[R] B` as multiplication by `a ⊗ b`. -/
lemma algebraTargetEquiv_smul (a b : A)
    (y : A ⊗[R] restrictModule R A (ModuleCat.of A B)) :
    algebraTargetEquiv R A B ((a ⊗ₜ[R] b) • y) =
      (a ⊗ₜ[R] algebraMap A B b) * algebraTargetEquiv R A B y := by
  induction y with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | tmul c n =>
    rw [targetTensor_smul_tmul, algebraTargetEquiv_tmul, algebraTargetEquiv_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg ((a * c) ⊗ₜ[R] ·)
      (Algebra.smul_def b (show B from n))

/-- The inverse of `algebraTargetEquiv` carries multiplication by `a ⊗ b` to the action of
`a ⊗ b`. -/
lemma algebraTargetEquiv_symm_mul (a b : A) (z : A ⊗[R] B) :
    (algebraTargetEquiv R A B).symm ((a ⊗ₜ[R] algebraMap A B b) * z) =
      (a ⊗ₜ[R] b) • (algebraTargetEquiv R A B).symm z :=
  (algebraTargetEquiv R A B).injective <| by
    rw [LinearEquiv.apply_symm_apply, algebraTargetEquiv_smul, LinearEquiv.apply_symm_apply]

/-! ### Descent data -/

/-- If `τ` is an isomorphism over `A ⊗[R] A`, then it is `A ⊗[R] A`-linear. -/
lemma algebraTransition_smul (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)
    (s : A ⊗[R] A) (x : restrictModule R A (ModuleCat.of A B) ⊗[R] A) :
    (algebraTargetEquiv R A B).symm (τ (algebraSourceEquiv R A B (s • x))) =
      s • (algebraTargetEquiv R A B).symm (τ (algebraSourceEquiv R A B x)) := by
  induction s with
  | add s t hs ht => simp only [add_smul, map_add, hs, ht]
  | tmul a b => rw [algebraSourceEquiv_smul, map_mul, hτ a b, algebraTargetEquiv_symm_mul]

/-- An isomorphism `τ : B ⊗[R] A ≃ A ⊗[R] B` over `A ⊗[R] A` as an isomorphism of
`A ⊗[R] A`-modules. -/
def algebraTransition (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b) :
    (restrictModule R A (ModuleCat.of A B) ⊗[R] A) ≃ₗ[A ⊗[R] A]
      (A ⊗[R] restrictModule R A (ModuleCat.of A B)) where
  toFun x := (algebraTargetEquiv R A B).symm (τ (algebraSourceEquiv R A B x))
  invFun y := (algebraSourceEquiv R A B).symm (τ.symm (algebraTargetEquiv R A B y))
  map_add' x y := by simp
  map_smul' s x := algebraTransition_smul R A B τ hτ s x
  left_inv x := by simp
  right_inv y := by simp

/-- The value of `algebraTransition` at `x` is `τ x`. -/
@[simp]
lemma algebraTransition_apply (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)
    (x : restrictModule R A (ModuleCat.of A B) ⊗[R] A) :
    algebraTransition R A B τ hτ x =
      (algebraTargetEquiv R A B).symm (τ (algebraSourceEquiv R A B x)) := rfl

/-- The descent datum of modules given by an isomorphism `τ` over `A ⊗[R] A` that satisfies the
cocycle condition. -/
def descentDataOfAlgebra (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)
    (hcoc : (transition12 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)).comp
        (transition01 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) =
      transition02 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) :
    DescentData.{u, u, u} R A where
  module := ModuleCat.of A B
  transition := algebraTransition R A B τ hτ
  cocycle := hcoc

/-! ### The invariant subalgebra -/

/-- The `R`-subalgebra of `B` of the elements `b` with `τ (b ⊗ 1) = 1 ⊗ b`. See also
[SGA, 1 VIII 1.6]. -/
def descentInvariants (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B)) : Subalgebra R B where
  carrier := {b : B | τ (b ⊗ₜ[R] (1 : A)) = (1 : A) ⊗ₜ[R] b}
  mul_mem' {b b'} hb hb' := by
    simp only [Set.mem_ofPred_eq] at hb hb' ⊢
    rw [show (b * b') ⊗ₜ[R] (1 : A) = (b ⊗ₜ[R] (1 : A)) * (b' ⊗ₜ[R] (1 : A)) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], map_mul, hb, hb',
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [← Algebra.TensorProduct.one_def, map_one, Algebra.TensorProduct.one_def]
  add_mem' {b b'} hb hb' := by
    simp only [Set.mem_ofPred_eq] at hb hb' ⊢
    rw [TensorProduct.add_tmul, map_add, hb, hb', TensorProduct.tmul_add]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [TensorProduct.zero_tmul, map_zero, TensorProduct.tmul_zero]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    rw [← Algebra.TensorProduct.algebraMap_apply, AlgEquiv.commutes,
      Algebra.TensorProduct.algebraMap_apply']

omit [Algebra A B] [IsScalarTower R A B] in
/-- An element `b` is invariant if and only if `τ (b ⊗ 1) = 1 ⊗ b`. -/
@[simp]
lemma mem_descentInvariants_iff (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B)) (b : B) :
    b ∈ descentInvariants R A B τ ↔ τ (b ⊗ₜ[R] (1 : A)) = (1 : A) ⊗ₜ[R] b := Iff.rfl

/-- An element of `B` is invariant for the descent datum of modules if and only if it lies in
`descentInvariants`. -/
lemma mem_invariantSubmodule_descentDataOfAlgebra (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)
    (hcoc : (transition12 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)).comp
        (transition01 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) =
      transition02 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) (b : B) :
    (show restrictModule R A (ModuleCat.of A B) from b) ∈
        invariantSubmodule R A (descentDataOfAlgebra R A B τ hτ hcoc) ↔
      b ∈ descentInvariants R A B τ := by
  rw [mem_descentInvariants_iff]
  exact (algebraTargetEquiv R A B).symm_apply_eq

/-! ### Effective descent for algebras -/

section FaithfullyFlat

variable [Module.FaithfullyFlat R A]

/-- The invariants of the descent datum of modules are the subalgebra `descentInvariants`. -/
def descentInvariantsEquiv (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)
    (hcoc : (transition12 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)).comp
        (transition01 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) =
      transition02 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) :
    (invariantSubmodule R A (descentDataOfAlgebra R A B τ hτ hcoc)) ≃ₗ[R]
      (descentInvariants R A B τ) where
  toFun x := ⟨show B from x.1,
    (mem_invariantSubmodule_descentDataOfAlgebra R A B τ hτ hcoc (show B from x.1)).1 x.2⟩
  invFun y := ⟨show restrictModule R A (ModuleCat.of A B) from y.1,
    (mem_invariantSubmodule_descentDataOfAlgebra R A B τ hτ hcoc y.1).2 y.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' r x := Subtype.ext (IsScalarTower.algebraMap_smul A r (show B from x.1))
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Let `A` be faithfully flat over `R` and `τ : B ⊗[R] A ≃ A ⊗[R] B` an isomorphism over `A ⊗[R] A`
that satisfies the cocycle condition. Then `A ⊗[R] C → B` is bijective for the `R`-subalgebra `C` of
invariants. -/
theorem bijective_productMap_descentInvariants (τ : (B ⊗[R] A) ≃ₐ[R] (A ⊗[R] B))
    (hτ : ∀ a b : A, τ (algebraMap A B a ⊗ₜ[R] b) = a ⊗ₜ[R] algebraMap A B b)
    (hcoc : (transition12 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)).comp
        (transition01 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) =
      transition02 R A (ModuleCat.of A B) (algebraTransition R A B τ hτ)) :
    Function.Bijective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R A B) (descentInvariants R A B τ).val) := by
  set D := descentDataOfAlgebra R A B τ hτ hcoc with hD
  set e := DescentData.invariantsBaseChangeEquiv R A D with he
  set g := TensorProduct.congr (LinearEquiv.refl R A)
    (descentInvariantsEquiv R A B τ hτ hcoc) with hg
  have key : ∀ x, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A B)
      (descentInvariants R A B τ).val (g x) = e x := by
    intro x
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]; rfl
    | tmul a c =>
      rw [hg, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        Algebra.TensorProduct.productMap_apply_tmul, he,
        DescentData.invariantsBaseChangeEquiv_tmul]
      exact (Algebra.smul_def a (show B from c.1)).symm
  have hfe : ⇑(Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R A B) (descentInvariants R A B τ).val) = e ∘ g.symm := by
    funext y
    have hy := key (g.symm y)
    rwa [LinearEquiv.apply_symm_apply] at hy
  rw [hfe]
  exact e.bijective.comp g.symm.bijective

end FaithfullyFlat

end ModuleCat
