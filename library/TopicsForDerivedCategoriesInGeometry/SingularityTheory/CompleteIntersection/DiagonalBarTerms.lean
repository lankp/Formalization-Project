/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.ExtendScalarsPushout
public import Preliminaries.CommutativeAlgebra.TensorProduct.TensorPowerPushout
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ExtensionBarResolution

/-!
# The terms of the two-sided bar resolution are tensor powers

Let `A` be a commutative algebra over a commutative ring `k`.  The term in degree `n` of the
two-sided bar resolution of `A` is the tensor power $A^{\otimes_k (n + 2)}$, on which `A ⊗[k] A`
acts through the first and the last factor, and the differential is the alternating sum of the
products of neighbouring factors.  For homomorphisms `φ : A → B` and `ψ : A → C` of `k`-algebras,
the base change of this term along `φ ⊗ ψ : A ⊗[k] A → B ⊗[k] C` is
$B \otimes_k A^{\otimes_k n} \otimes_k C$, on which `B ⊗[k] C` acts through the outer factors.

## Main definitions

* `DCAG.CompleteIntersection.tensorPowerBimodule`: $A^{\otimes_k (n + 1)}$ over `A ⊗[k] A`.
* `DCAG.CompleteIntersection.barTermIso`: the terms of the augmented bar resolution.
* `DCAG.CompleteIntersection.diagonalBarResolutionXIso`: the terms of the bar resolution.
* `DCAG.CompleteIntersection.extendDiagonalBarResolutionXIso`,
  `DCAG.CompleteIntersection.extensionBarResolutionXIso`: their base changes to `R ⊗[k] R`
  and to `A ⊗[k] R`, for an extension `A → R`.

## Main results

* `DCAG.CompleteIntersection.barTermEquiv_barD`: the differential on pure tensors.
* `DCAG.CompleteIntersection.extendTensorPowerBimoduleMapIso_hom_map_mk`: the base
  changes of the terms on pure tensors.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
* [Wei94] C. A. Weibel, *An introduction to homological algebra*, §8.6.12.
-/

@[expose] public section

open CategoryTheory ModuleCat TensorPower

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

set_option quotPrecheck false in
/-- The second inclusion `A → A ⊗[k] A`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom

/-! ### The tensor powers as bimodules -/

/-- The tensor power $A^{\otimes_k (n + 1)}$ as a module over `A ⊗[k] A`, acting through the first
and the last factor. -/
def tensorPowerBimodule (n : ℕ) : ModuleCat.{u} (A ⊗[k] A) :=
  (restrictScalars.{u, u, u} (outerFactors k A n).toRingHom).obj (ModuleCat.of _ (⨂[k]^(n + 1) A))

/-- The underlying additive group of `tensorPowerBimodule k A n` is $A^{\otimes_k (n + 1)}$. -/
def tensorPowerBimoduleEquiv (n : ℕ) : tensorPowerBimodule k A n ≃+ ⨂[k]^(n + 1) A :=
  AddEquiv.refl _

variable {k A} in
/-- An element `x` of `A ⊗[k] A` acts on the tensor power `tensorPowerBimodule k A n` as the
multiplication by its image under the homomorphism to the first and the last factor. -/
@[simp]
lemma tensorPowerBimoduleEquiv_smul {n : ℕ} (x : A ⊗[k] A) (w : tensorPowerBimodule k A n) :
    tensorPowerBimoduleEquiv k A n (x • w) =
      outerFactors k A n x * tensorPowerBimoduleEquiv k A n w :=
  rfl

variable {k A} in
/-- The action of `A ⊗[k] A` on the outer factors:
$(a \otimes b) \cdot (x \otimes v \otimes y) = ax \otimes v \otimes by$. -/
lemma tmul_smul_tprod {n : ℕ} (a b x y : A) (v : Fin n → A) :
    (a ⊗ₜ[k] b) • (tensorPowerBimoduleEquiv k A (n + 1)).symm (PiTensorProduct.tprod k
        (Fin.cons x (Fin.snoc v y : Fin (n + 1) → A) : Fin (n + 2) → A)) =
      (tensorPowerBimoduleEquiv k A (n + 1)).symm (PiTensorProduct.tprod k
        (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → A) : Fin (n + 2) → A)) :=
  outerFactors_tmul_mul_tprod_cons_snoc k A n a b x y v

/-- The isomorphism of `A` with its first tensor power, as a morphism of bimodules. -/
def diagonalModuleToTensorPowerBimodule : diagonalModule k A ⟶ tensorPowerBimodule k A 0 :=
  ModuleCat.ofHom (X := diagonalModule k A) (Y := tensorPowerBimodule k A 0)
    { toFun a := (tensorPowerBimoduleEquiv k A 0).symm (oneAlgEquiv k A (diagonalModuleEquiv k A a))
      map_add' := map_add (((tensorPowerBimoduleEquiv k A 0).symm.toAddMonoidHom.comp
        (oneAlgEquiv k A).toRingHom.toAddMonoidHom).comp (diagonalModuleEquiv k A).toAddMonoidHom)
      map_smul' x a := (tensorPowerBimoduleEquiv k A 0).injective
        (((congrArg (oneAlgEquiv k A) (diagonalModuleEquiv_smul x a)).trans
          (map_mul (oneAlgEquiv k A) _ _)).trans
            (congrArg (· * _) (outerFactors_zero k A x).symm)) }

/-- The diagonal bimodule `A` is the first tensor power of `A`. -/
def diagonalModuleIsoTensorPowerBimodule : diagonalModule k A ≅ tensorPowerBimodule k A 0 :=
  haveI : IsIso (diagonalModuleToTensorPowerBimodule k A) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (((tensorPowerBimoduleEquiv k A 0).symm.bijective.comp (oneAlgEquiv k A).bijective).comp
        (diagonalModuleEquiv k A).bijective)
  asIso (diagonalModuleToTensorPowerBimodule k A)

/-- The base change of $A^{\otimes_k (n + 1)}$ along the second inclusion adjoins a first factor. -/
def extendTensorPowerBimoduleIso (n : ℕ) :
    (extendScalars.{u, u, u} ι₂).obj ((restrictScalars.{u, u, u} ι₂).obj
      (tensorPowerBimodule k A n)) ≅ tensorPowerBimodule k A (n + 1) :=
  (extendScalars.{u, u, u} ι₂).mapIso (restrictScalarsComp'App ι₂
    (outerFactors k A n).toRingHom _ rfl (ModuleCat.of _ (⨂[k]^(n + 1) A))).symm ≪≫
      extendScalarsPushoutIso _ _ _ _ (isPushout_outerFactors_tail k A n)

/-- The isomorphism from the extension of scalars of a tensor power of `A` along the second
inclusion `A → A ⊗[k] A` to the next tensor power sends `x ⊗ w` to the product of `x`, placed in the
outer factors, and of `w`, placed in all factors but the first. -/
lemma extendTensorPowerBimoduleIso_hom_mk (n : ℕ) (x : A ⊗[k] A) (w : tensorPowerBimodule k A n) :
    tensorPowerBimoduleEquiv k A (n + 1) ((extendTensorPowerBimoduleIso k A n).hom
      (ExtendScalars.mk (M := (restrictScalars.{u, u, u} ι₂).obj (tensorPowerBimodule k A n))
        ι₂ x w)) =
      outerFactors k A (n + 1) x * tail k A (n + 1) (tensorPowerBimoduleEquiv k A n w) :=
  (congrArg (extendScalarsPushoutIso _ _ _ _ (isPushout_outerFactors_tail k A n)).hom
    (ExtendScalars.map_mk ι₂ (restrictScalarsComp'App ι₂ (outerFactors k A n).toRingHom _ rfl
      (ModuleCat.of _ (⨂[k]^(n + 1) A))).inv x w)).trans
    (extendScalarsPushoutIso_hom_mk _ _ _ _ (isPushout_outerFactors_tail k A n) x w)

/-! ### The terms -/

/-- The terms of the augmented two-sided bar resolution of `A`: the term with index `n`, which is in
degree `n - 1`, is $A^{\otimes_k (n + 1)}$ with `A ⊗[k] A` acting on the two outer factors. -/
def barTermIso : ∀ n, barResolutionObj ι₂ (diagonalModule k A) n ≅ tensorPowerBimodule k A n
  | 0 => diagonalModuleIsoTensorPowerBimodule k A
  | n + 1 => (extendScalars.{u, u, u} ι₂).mapIso
      ((restrictScalars.{u, u, u} ι₂).mapIso (barTermIso n)) ≪≫ extendTensorPowerBimoduleIso k A n

/-- The elements of the terms of the augmented two-sided bar resolution as tensors. -/
def barTermEquiv (n : ℕ) :
    barResolutionObj ι₂ (diagonalModule k A) n ≃+ ⨂[k]^(n + 1) A :=
  (barTermIso k A n).toLinearEquiv.toAddEquiv.trans (tensorPowerBimoduleEquiv k A n)

/-- The identification of the terms of the two-sided bar resolution with tensor powers of `A` is
linear over `A ⊗[k] A`, which acts on the tensor power through the first and the last factor. -/
lemma barTermEquiv_smul (n : ℕ) (x : A ⊗[k] A)
    (m : barResolutionObj ι₂ (diagonalModule k A) n) :
    barTermEquiv k A n (x • m) = outerFactors k A n x * barTermEquiv k A n m :=
  (congrArg (tensorPowerBimoduleEquiv k A n) (map_smul (barTermIso k A n).hom.hom x m)).trans
    (tensorPowerBimoduleEquiv_smul x _)

/-- On the term of index zero, the diagonal bimodule, the identification of the terms of the
augmented bar resolution with tensor powers sends `a` to `a` in the tensor power with one factor. -/
lemma barTermEquiv_zero (a : A) :
    barTermEquiv k A 0 ((diagonalModuleEquiv k A).symm a) = oneAlgEquiv k A a :=
  rfl

/-- The identification of the terms of the augmented bar resolution with tensor powers sends the
class of `x ⊗ m` in the term of index `n + 1` to the product of `x`, placed in the outer factors,
and of the image of `m`, placed in all factors but the first. -/
lemma barTermEquiv_succ_mk (n : ℕ) (x : A ⊗[k] A)
    (m : barResolutionObj ι₂ (diagonalModule k A) n) :
    barTermEquiv k A (n + 1) (ExtendScalars.mk
      (M := (restrictScalars.{u, u, u} ι₂).obj (barResolutionObj ι₂ (diagonalModule k A) n))
        ι₂ x m) =
      outerFactors k A (n + 1) x * tail k A (n + 1) (barTermEquiv k A n m) :=
  (congrArg (fun z ↦ tensorPowerBimoduleEquiv k A (n + 1)
      ((extendTensorPowerBimoduleIso k A n).hom z))
    (ExtendScalars.map_mk ι₂ ((restrictScalars.{u, u, u} ι₂).map (barTermIso k A n).hom) x m)).trans
      (extendTensorPowerBimoduleIso_hom_mk k A n x _)

/-- The tensor `a ⊗ w` is the element `(a ⊗ 1) ⊗ w` of the next term. -/
lemma barTermEquiv_symm_cons (n : ℕ) (a : A) (w : Fin (n + 1) → A) :
    (barTermEquiv k A (n + 1)).symm (PiTensorProduct.tprod k (Fin.cons a w : Fin (n + 2) → A)) =
      ExtendScalars.mk
        (M := (restrictScalars.{u, u, u} ι₂).obj (barResolutionObj ι₂ (diagonalModule k A) n))
          ι₂ (a ⊗ₜ[k] 1) ((barTermEquiv k A n).symm (PiTensorProduct.tprod k w)) := by
  refine (barTermEquiv k A (n + 1)).symm_apply_eq.2
    (Eq.trans ?_ (barTermEquiv_succ_mk k A n _ _).symm)
  rw [AddEquiv.apply_symm_apply, outerFactors_tmul_one_mul_tail, consAlgEquiv_tmul_tprod]

/-! ### The differential -/

/-- The differential of the augmented two-sided bar resolution of `A` is
$$a_0 \otimes \dots \otimes a_{n + 1} \mapsto \sum_{j = 0}^{n} (-1)^j\, a_0 \otimes \dots
\otimes a_j a_{j + 1} \otimes \dots \otimes a_{n + 1}.$$ -/
theorem barTermEquiv_barD (n : ℕ) (v : Fin (n + 2) → A) :
    barTermEquiv k A n ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k A) n
        ((barTermEquiv k A (n + 1)).symm (PiTensorProduct.tprod k v))) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v) := by
  induction n with
  | zero =>
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨_, _, (Fin.cons_self_tail v).symm⟩
    rw [barTermEquiv_symm_cons]
    refine (congrArg (barTermEquiv k A 0) (extendRestrictScalarsAdj_barD_zero_mk ι₂
      (diagonalModule k A) (a ⊗ₜ[k] 1) _)).trans ?_
    refine (barTermEquiv_smul k A 0 _ _).trans ?_
    rw [AddEquiv.apply_symm_apply, outerFactors_tmul_one_mul_tprod]
    simp
  | succ n ih =>
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨_, _, (Fin.cons_self_tail v).symm⟩
    rw [barTermEquiv_symm_cons]
    refine (congrArg (barTermEquiv k A (n + 1)) (extendRestrictScalarsAdj_barD_succ_mk ι₂
      (diagonalModule k A) n (a ⊗ₜ[k] 1) _)).trans ?_
    refine (map_sub _ _ _).trans ?_
    refine (congrArg₂ (· - ·) (barTermEquiv_smul k A (n + 1) _ _)
      (barTermEquiv_succ_mk k A n _ _)).trans ?_
    rw [AddEquiv.apply_symm_apply, outerFactors_tmul_one_mul_tprod, Fin.sum_univ_succ]
    refine (sub_eq_add_neg _ _).trans (congrArg₂ (· + ·) (by simp) ?_)
    rw [outerFactors_tmul_one_mul_tail]
    let L : ⨂[k]^(n + 1) A →ₗ[k] ⨂[k]^(n + 2) A :=
      (consLinearEquiv k A (n + 1)).toLinearMap ∘ₗ TensorProduct.mk k A _ a
    have hL (v : Fin (n + 1) → A) : L (PiTensorProduct.tprod k v) =
        PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 2) → A) :=
      consLinearEquiv_tmul_tprod k A (n + 1) a v
    refine (congrArg (fun z ↦ -L z) (ih w)).trans ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, hL, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, ← Fin.succ_castSucc,
      Fin.contractNth_succ_cons]

/-! ### The bar resolution and its base change -/

variable (n : ℕ)

/-- **Remark 4.3** (`rmk:bar_notation`), the terms of the bar resolution: the term in degree `n` of
the two-sided bar resolution of `A` is $A^{\otimes_k (n + 2)}$, with `A ⊗[k] A` acting on the two
outer factors.

Source statement: "Since $k$ is a field, the bar resolution has terms $A^{\otimes_k(n+2)}$ in
homological degree $n\geq0$, which are free $A\otimes_k A$-modules."

Here `k` is a commutative ring over which `A` is projective.  The action is `tmul_smul_tprod`, the
differential is `barTermEquiv_barD`, and the terms are free if `A` is free over `k`
(`free_diagonalBarResolution_X`). -/
@[paper Lan26l "rmk:bar_notation" "(terms of the bar resolution)"]
def diagonalBarResolutionXIso [Module.Projective k A] :
    (diagonalBarResolution k A).complex.X n ≅ tensorPowerBimodule k A (n + 1) :=
  barTermIso k A (n + 1)

variable {k A} {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  (φ : A →ₐ[k] B) (ψ : A →ₐ[k] C)

variable (k A B C) in
/-- The module $(B \otimes_k A^{\otimes_k n}) \otimes_k C$ over `B ⊗[k] C`, acting on the two outer
factors. -/
def outerTensorBimodule (n : ℕ) : ModuleCat.{u} (B ⊗[k] C) :=
  (restrictScalars.{u, u, u} (outerInclusion k B C (⨂[k]^n A)).toRingHom).obj
    (ModuleCat.of _ ((B ⊗[k] ⨂[k]^n A) ⊗[k] C))

variable (k A B C) in
/-- The underlying additive group of `outerTensorBimodule k A B C n` is
$(B \otimes_k A^{\otimes_k n}) \otimes_k C$. -/
def outerTensorBimoduleEquiv (n : ℕ) :
    outerTensorBimodule k A B C n ≃+ (B ⊗[k] ⨂[k]^n A) ⊗[k] C :=
  AddEquiv.refl _

/-- The action of `B ⊗[k] C` on the outer factors:
$(b \otimes c) \cdot (x \otimes v \otimes y) = bx \otimes v \otimes cy$. -/
lemma outerTensorBimoduleEquiv_tmul_smul (b x : B) (c y : C) (v : ⨂[k]^n A) :
    outerTensorBimoduleEquiv k A B C n ((b ⊗ₜ[k] c) •
        (outerTensorBimoduleEquiv k A B C n).symm ((x ⊗ₜ[k] v) ⊗ₜ[k] y)) =
      ((b * x) ⊗ₜ[k] v) ⊗ₜ[k] (c * y) := by
  have h : outerInclusion k B C (⨂[k]^n A) (b ⊗ₜ[k] c) * ((x ⊗ₜ[k] v) ⊗ₜ[k] y) =
      ((b * x) ⊗ₜ[k] v) ⊗ₜ[k] (c * y) := by
    rw [outerInclusion_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul]
  exact h

/-- The base change of $A^{\otimes_k (n + 2)}$ along `φ ⊗ ψ : A ⊗[k] A → B ⊗[k] C` is
$B \otimes_k A^{\otimes_k n} \otimes_k C$. -/
def extendTensorPowerBimoduleMapIso :
    (extendScalars.{u, u, u} (Algebra.TensorProduct.map φ ψ).toRingHom).obj
      (tensorPowerBimodule k A (n + 1)) ≅ outerTensorBimodule k A B C n :=
  extendScalarsPushoutIso _ _ _ _ (isPushout_outerFactors_map n φ ψ)

/-- The base change isomorphism on elements:
$(b \otimes c) \otimes (x \otimes v \otimes y) \mapsto b\varphi(x) \otimes v \otimes c\psi(y)$. -/
lemma extendTensorPowerBimoduleMapIso_hom_mk (b : B) (c : C) (x y : A) (v : Fin n → A) :
    outerTensorBimoduleEquiv k A B C n ((extendTensorPowerBimoduleMapIso n φ ψ).hom
      (ExtendScalars.mk (Algebra.TensorProduct.map φ ψ).toRingHom (b ⊗ₜ[k] c)
        ((tensorPowerBimoduleEquiv k A (n + 1)).symm (PiTensorProduct.tprod k
          (Fin.snoc (Fin.cons x v : Fin (n + 1) → A) y : Fin (n + 2) → A))))) =
      ((b * φ x) ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] (c * ψ y) := by
  refine (extendScalarsPushoutIso_hom_mk _ _ _ _ (isPushout_outerFactors_map n φ ψ) _ _).trans ?_
  exact (congrArg (outerInclusion k B C (⨂[k]^n A) (b ⊗ₜ[k] c) * ·)
    (mapOuter_tprod n φ ψ x y v)).trans
      (outerTensorBimoduleEquiv_tmul_smul n b (φ x) c (ψ y) (PiTensorProduct.tprod k v))

/-- The base change along `φ ⊗ ψ` of the term in degree `n` of the two-sided bar resolution of `A`
sends $1 \otimes (x \otimes v \otimes y)$ to $\varphi(x) \otimes v \otimes \psi(y)$. -/
lemma extendTensorPowerBimoduleMapIso_hom_map_mk [Module.Projective k A] (x y : A) (v : Fin n → A) :
    ((extendScalars.{u, u, u} (Algebra.TensorProduct.map φ ψ).toRingHom).mapIso
      (diagonalBarResolutionXIso k A n) ≪≫ extendTensorPowerBimoduleMapIso n φ ψ).hom
        (ExtendScalars.mk (Algebra.TensorProduct.map φ ψ).toRingHom 1
          ((barTermEquiv k A (n + 1)).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → A) : Fin (n + 2) → A)))) =
      (outerTensorBimoduleEquiv k A B C n).symm
        ((φ x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] ψ y) := by
  have h : (diagonalBarResolutionXIso k A n).hom ((barTermEquiv k A (n + 1)).symm
      (PiTensorProduct.tprod k (Fin.cons x (Fin.snoc v y : Fin (n + 1) → A) :
        Fin (n + 2) → A))) = (tensorPowerBimoduleEquiv k A (n + 1)).symm
          (PiTensorProduct.tprod k (Fin.snoc (Fin.cons x v : Fin (n + 1) → A) y :
            Fin (n + 2) → A)) := by
    rw [← Fin.cons_snoc_eq_snoc_cons]
    exact (barTermEquiv k A (n + 1)).apply_symm_apply _
  refine (congrArg (extendTensorPowerBimoduleMapIso n φ ψ).hom ((ExtendScalars.map_mk _ _ _ _).trans
    (congrArg (ExtendScalars.mk _ 1) h))).trans ?_
  refine (outerTensorBimoduleEquiv k A B C n).injective
    ((extendTensorPowerBimoduleMapIso_hom_mk n φ ψ 1 1 x y v).trans ?_)
  rw [_root_.one_mul, _root_.one_mul]
  exact (AddEquiv.apply_symm_apply _ _).symm

variable {R : Type u} [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- **Remark 4.3** (`rmk:bar_notation`), the terms of the bar complex of $\mathcal T_{R/A}$: the
term in degree `n` is $R \otimes_k A^{\otimes_k n} \otimes_k R$, with the two actions of `R` on the
outer factors.

Source statement: "By tensoring this resolution over $A\otimes_k A$ with $R\otimes_k R$, we obtain a
complex whose term in homological degree $n$ is $R\otimes_k A^{\otimes_k n}\otimes_k R$." -/
@[paper Lan26l "rmk:bar_notation" "(terms of the bar complex)"]
def extendDiagonalBarResolutionXIso [Module.Projective k P.Ring] :
    (extendScalars.{u, u, u} (extensionTensorMap P)).obj
      ((diagonalBarResolution k P.Ring).complex.X n) ≅ outerTensorBimodule k P.Ring R R n :=
  (extendScalars.{u, u, u} (extensionTensorMap P)).mapIso (diagonalBarResolutionXIso k P.Ring n) ≪≫
    extendTensorPowerBimoduleMapIso n (IsScalarTower.toAlgHom k P.Ring R)
      (IsScalarTower.toAlgHom k P.Ring R)

/-- **Remark 4.3** (`rmk:bar_notation`), the terms of the resolution of `R` over `A`: the term in
degree `n` is $A \otimes_k A^{\otimes_k n} \otimes_k R$, with `A` acting on the first factor and `R`
on the last.

Source statement: "The resulting complex is a resolution of $R$ by free left $A$-modules with a
compatible right $R$-action: its terms are $A\otimes_k A^{\otimes_k n}\otimes_k R$, and the usual
contracting homotopy of the augmented bar complex is right $R$-linear."

The terms are free over `A` by `free_extensionBarResolution_X`. -/
@[paper Lan26l "rmk:bar_notation" "(terms of the resolution of R)"]
def extensionBarResolutionXIso [Module.Projective k P.Ring] :
    (extensionBarResolution P).complex.X n ≅ outerTensorBimodule k P.Ring P.Ring R n :=
  (extendScalars.{u, u, u} (extensionTensorRight P)).mapIso
      (diagonalBarResolutionXIso k P.Ring n) ≪≫
    extendTensorPowerBimoduleMapIso n (AlgHom.id k P.Ring) (IsScalarTower.toAlgHom k P.Ring R)

end DCAG.CompleteIntersection
