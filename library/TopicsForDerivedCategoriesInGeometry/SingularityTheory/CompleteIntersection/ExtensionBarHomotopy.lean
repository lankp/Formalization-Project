/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBarTerms
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeTor

/-!
# The bar resolution of a quotient as a tensor product, and its contracting homotopy

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R` with `A = P.Ring` projective over `k`.  The bar resolution of
`R` over `A ⊗[k] R` (`extensionBarResolution`) is the two-sided bar resolution of `A` tensored over
its right `A`-action with `R`.  Its term in degree `n` is
$A \otimes_k A^{\otimes_k n} \otimes_k R$, and the contracting homotopy
$a \otimes v \otimes r \mapsto 1 \otimes a \otimes v \otimes r$ of the augmented complex is linear
for the right action of `R`.

## Main definitions

* `DCAG.CompleteIntersection.barRightTensorIso`: for a bimodule `X` over `A`, the `R`-module
  $X \otimes_A R$, for the right `A`-action, is the base change of `X` along
  `A ⊗[k] A → A ⊗[k] R`.
* `DCAG.CompleteIntersection.extensionBarHomotopy`: the contracting homotopy.
* `DCAG.CompleteIntersection.extensionBarTermEquiv`: the terms of the resolution.

## Main results

* `DCAG.CompleteIntersection.extensionBarHomotopy_comp_d_zero`,
  `DCAG.CompleteIntersection.extensionBarHomotopy_comp_d_succ`: the homotopy is contracting.
* `DCAG.CompleteIntersection.extensionBarHomotopy_extensionBarTermEquiv_symm`: the homotopy
  on pure tensors.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory ModuleCat TensorPower

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The second inclusion `A → A ⊗[k] A`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → A ⊗[k] R`. -/
local notation "j₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom

/-- For an `A ⊗[k] A`-module `X`, the `R`-module `R ⊗[A] X`, where `A` acts on `X` through the
second factor, is `(A ⊗[k] R) ⊗[A ⊗[k] A] X`, naturally in `X`. -/
def barRightTensorIso :
    restrictScalars.{u, u, u} ι₂ ⋙ extendScalars.{u, u, u} (algebraMap P.Ring R) ≅
      extendScalars.{u, u, u} (extensionTensorRight P) ⋙ restrictScalars.{u, u, u} j₂ :=
  extendScalarsBaseChangeIso ι₂ (algebraMap P.Ring R) (extensionTensorRight P) j₂
    (isPushout_extensionTensorRight P)

/-- The isomorphism from the extension of scalars to `R` of a bimodule `X` over `A`, for its right
action, to the extension of scalars of `X` along `A ⊗[k] A → A ⊗[k] R` sends `r ⊗ x` to
`(1 ⊗ r) ⊗ x`. -/
lemma barRightTensorIso_hom_app_mk (X : ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) (r : R) (x : X) :
    (barRightTensorIso P).hom.app X (ExtendScalars.mk
      (M := (restrictScalars.{u, u, u} ι₂).obj X) (algebraMap P.Ring R) r x) =
        ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r) x :=
  hom_app_mk_of_eq_extendScalarsBaseChangeIso rfl rfl X x

/-- The isomorphism from the extension of scalars of a bimodule `X` over `A` along
`A ⊗[k] A → A ⊗[k] R` to the extension of scalars to `R` for the right action sends `(1 ⊗ r) ⊗ x` to
`r ⊗ x`. -/
lemma barRightTensorIso_inv_app_mk (X : ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) (r : R) (x : X) :
    (barRightTensorIso P).inv.app X
        (ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r) x) =
      ExtendScalars.mk (M := (restrictScalars.{u, u, u} ι₂).obj X) (algebraMap P.Ring R) r x :=
  inv_app_mk_of_eq_extendScalarsBaseChangeIso rfl rfl X x

/-! ### The contracting homotopy -/

/-- The contracting homotopy of the augmented bar resolution of `R`: the `R`-linear maps
`x ↦ 1 ⊗ x` between the terms, where the term with index `n` is in degree `n - 1`. -/
def extensionBarHomotopy (n : ℕ) :
    (restrictScalars.{u, u, u} j₂).obj ((extendScalars.{u, u, u} (extensionTensorRight P)).obj
        (barResolutionObj ι₂ (diagonalModule k P.Ring) n)) ⟶
      (restrictScalars.{u, u, u} j₂).obj ((extendScalars.{u, u, u} (extensionTensorRight P)).obj
        (barResolutionObj ι₂ (diagonalModule k P.Ring) (n + 1))) :=
  (extendRestrictScalarsAdj.{u, u, u} ι₂).mapBarUnit (barRightTensorIso P).symm
    (diagonalModule k P.Ring) n

/-- The contracting homotopy of the augmented bar resolution of `R` sends the element `(1 ⊗ r) ⊗ x`
of the term of index `n` to `(1 ⊗ r) ⊗ (1 ⊗ x)` in the next term. -/
lemma extensionBarHomotopy_mk (n : ℕ) (r : R)
    (x : barResolutionObj ι₂ (diagonalModule k P.Ring) n) :
    extensionBarHomotopy P n
        (ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r) x) =
      ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r) (ExtendScalars.mk
        (M := (restrictScalars.{u, u, u} ι₂).obj (barResolutionObj ι₂ (diagonalModule k P.Ring) n))
          ι₂ 1 x) := by
  refine (ConcreteCategory.congr_hom (Adjunction.mapBarUnit_eq _ _ _ n) _).trans ?_
  refine (congrArg (fun z ↦ (barRightTensorIso P).hom.app _
    ((extendScalars.{u, u, u} (algebraMap P.Ring R)).map
      ((extendRestrictScalarsAdj.{u, u, u} ι₂).barUnit (diagonalModule k P.Ring) n) z))
        (barRightTensorIso_inv_app_mk P _ r x)).trans ?_
  refine (congrArg ((barRightTensorIso P).hom.app _).hom (ExtendScalars.map_mk _ _ r _)).trans
    ((barRightTensorIso_hom_app_mk P _ r _).trans ?_)
  exact congrArg (ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r))
    (extendRestrictScalarsAdj_barUnit_apply ι₂ _ n x)

/-- The homotopy is a section of the augmentation. -/
lemma extensionBarHomotopy_comp_d_zero :
    extensionBarHomotopy P 0 ≫ (restrictScalars.{u, u, u} j₂).map
      ((extendScalars.{u, u, u} (extensionTensorRight P)).map
        ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) 0)) = 𝟙 _ :=
  (extendRestrictScalarsAdj.{u, u, u} ι₂).mapBarUnit_comp_map_barD_zero _ _

/-- The homotopy `s` satisfies `d s + s d = 1`. -/
lemma extensionBarHomotopy_comp_d_succ (n : ℕ) :
    extensionBarHomotopy P (n + 1) ≫ (restrictScalars.{u, u, u} j₂).map
        ((extendScalars.{u, u, u} (extensionTensorRight P)).map
          ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) (n + 1))) =
      𝟙 _ - (restrictScalars.{u, u, u} j₂).map
        ((extendScalars.{u, u, u} (extensionTensorRight P)).map
          ((extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k P.Ring) n)) ≫
            extensionBarHomotopy P n :=
  (extendRestrictScalarsAdj.{u, u, u} ι₂).mapBarUnit_comp_map_barD_succ _ _ n

/-! ### The terms -/

variable [Module.Projective k P.Ring]

/-- The elements of the term in degree `n` of the bar resolution of `R` as tensors in
$(A \otimes_k A^{\otimes_k n}) \otimes_k R$. -/
def extensionBarTermEquiv (n : ℕ) :
    (extensionBarResolution P).complex.X n ≃+ (P.Ring ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R :=
  (extensionBarResolutionXIso n P).toLinearEquiv.toAddEquiv.trans
    (outerTensorBimoduleEquiv k P.Ring P.Ring R n)

/-- For a presentation `A → R` with `A` projective over `k`, the identification of the term of
degree `n` of the bar resolution of `R` with the tensor product of `A`, the `n`-fold tensor power of
`A` and `R` sends the class of `x ⊗ v₁ ⊗ ⋯ ⊗ vₙ ⊗ y` to `x ⊗ (v₁ ⊗ ⋯ ⊗ vₙ) ⊗ y'`, with `y'` the
image of `y` in `R`. -/
lemma extensionBarTermEquiv_mk (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring) :
    extensionBarTermEquiv P n (ExtendScalars.mk (extensionTensorRight P) 1
        ((barTermEquiv k P.Ring (n + 1)).symm (PiTensorProduct.tprod k
          (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
      (x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y :=
  (congrArg (outerTensorBimoduleEquiv k P.Ring P.Ring R n)
    (extendTensorPowerBimoduleMapIso_hom_map_mk n (AlgHom.id k P.Ring)
      (IsScalarTower.toAlgHom k P.Ring R) x y v)).trans (AddEquiv.apply_symm_apply _ _)

/-- The action of `A ⊗[k] R` on the outer factors. -/
lemma tmul_smul_extensionBarTermEquiv_symm (n : ℕ) (b x : P.Ring) (c y : R) (w : ⨂[k]^n P.Ring) :
    (b ⊗ₜ[k] c) • (extensionBarTermEquiv P n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
      (extensionBarTermEquiv P n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y)) := by
  let f := (extensionBarResolutionXIso n P).toLinearEquiv
  refine f.injective ((map_smul f _ _).trans ((congrArg ((b ⊗ₜ[k] c) • ·)
    (f.apply_symm_apply _)).trans (Eq.trans ?_ (f.apply_symm_apply _).symm)))
  exact (outerTensorBimoduleEquiv k P.Ring P.Ring R n).injective
    ((outerTensorBimoduleEquiv_tmul_smul n b x c y w).trans (AddEquiv.apply_symm_apply _ _).symm)

/-- The tensor $a \otimes v \otimes r$ is $1 \otimes r$ times the image of
$a \otimes v \otimes 1$. -/
lemma extensionBarTermEquiv_symm_tmul_tprod_tmul (n : ℕ) (a : P.Ring) (v : Fin n → P.Ring) (r : R) :
    (extensionBarTermEquiv P n).symm ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] r) =
      ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r)
        ((barTermEquiv k P.Ring (n + 1)).symm (PiTensorProduct.tprod k
          (Fin.cons a (Fin.snoc v 1 : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring))) := by
  have h := (extensionBarTermEquiv P n).symm_apply_eq.2 (extensionBarTermEquiv_mk P n a 1 v).symm
  have h' := tmul_smul_extensionBarTermEquiv_symm P n 1 a r (algebraMap P.Ring R 1)
    (PiTensorProduct.tprod k v)
  rw [h, _root_.one_mul, map_one, _root_.mul_one] at h'
  exact h'.symm.trans ((ExtendScalars.smul_mk _ _ _ _).trans
    (congrArg (fun w ↦ ExtendScalars.mk (extensionTensorRight P) w _) (_root_.mul_one _)))

/-- The contracting homotopy is
$a \otimes v \otimes r \mapsto 1 \otimes a \otimes v \otimes r$. -/
lemma extensionBarHomotopy_extensionBarTermEquiv_symm (n : ℕ) (a : P.Ring) (v : Fin n → P.Ring)
    (r : R) :
    extensionBarHomotopy P (n + 1)
        ((extensionBarTermEquiv P n).symm ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] r)) =
      (extensionBarTermEquiv P (n + 1)).symm
        ((1 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 1) → P.Ring)) ⊗ₜ[k] r) := by
  rw [extensionBarTermEquiv_symm_tmul_tprod_tmul]
  refine (extensionBarHomotopy_mk P (n + 1) r _).trans
    (Eq.trans ?_ (extensionBarTermEquiv_symm_tmul_tprod_tmul P (n + 1) 1 _ r).symm)
  refine congrArg (ExtendScalars.mk (extensionTensorRight P) ((1 : P.Ring) ⊗ₜ[k] r)) ?_
  rw [← Fin.cons_snoc_eq_snoc_cons]
  exact (barTermEquiv_symm_cons k P.Ring (n + 1) 1 _).symm

end DCAG.CompleteIntersection
