/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTruncationTriangle
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBarTerms
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeAugmentation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeMap

/-!
# The characterization of the morphism $\theta_{R/A}$

Let `A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  This file describes the
truncation triangle
$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \xrightarrow{\theta_{R/A}} (I / I^2)[2]$ of
[Lan26l, Remark 4.3] on elements of the bar complex of $\mathcal T_{R/A}$: on $H^0$ the class of
$1 \otimes 1$ corresponds to `1`, and on $H^{-1}$ the class of the cycle $1 \otimes i \otimes 1$
corresponds to the class of `i` in `I / I ^ 2`.

## Main results

* `DCAG.CompleteIntersection.homologyFunctor_map_conormalTruncationTriangle_mor₁`,
  `DCAG.CompleteIntersection.homologyFunctor_map_conormalTruncationTriangle_mor₂`: the
  first two morphisms of the triangle on cohomology.
* `DCAG.CompleteIntersection.exists_barComplex_conormalTruncationTriangle`: the bar
  resolution, the triangle and $\theta_{R/A}$ on elements.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory Pretriangulated TensorPower

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat DerivedCategory

open DerivedCategory.TStructure (t)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)
  [Module.Projective k P.Ring] [Module.Projective k R]

section Bar

variable {A : Type u} [CommRing A] [Algebra k A]

omit [Algebra k R] in
/-- The tensor `b` of length one is the element `b` of the diagonal bimodule. -/
lemma barTermEquiv_symm_tprod_singleton (b : A) :
    (barTermEquiv k A 0).symm (PiTensorProduct.tprod k ![b]) = (diagonalModuleEquiv k A).symm b :=
  (barTermEquiv k A 0).symm_apply_eq.2 ((barTermEquiv_zero k A b).trans
    ((oneAlgEquiv_apply k A b).trans (congrArg _ (funext fun i ↦ by fin_cases i; rfl)))).symm

/-- The element `a ⊗ b` of degree zero of the two-sided bar resolution. -/
lemma barTermEquiv_symm_tprod_pair (a b : A) :
    (barTermEquiv k A 1).symm (PiTensorProduct.tprod k ![a, b]) =
      ExtendScalars.mk (M := (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeRight
        (R := k) (A := A) (B := A)).toRingHom).obj (diagonalModule k A)) _ (a ⊗ₜ[k] 1)
          ((diagonalModuleEquiv k A).symm b) :=
  (barTermEquiv_symm_cons k A 0 a ![b]).trans
    (congrArg (ExtendScalars.mk _ _) (barTermEquiv_symm_tprod_singleton b))

/-- The action of `A ⊗[k] A` on the two outer factors of the terms of the bar resolution. -/
lemma tmul_smul_barTermEquiv_symm (n : ℕ) (a b x y : A) (v : Fin n → A) :
    (a ⊗ₜ[k] b) • (barTermEquiv k A (n + 1)).symm (PiTensorProduct.tprod k
        (Fin.cons x (Fin.snoc v y : Fin (n + 1) → A) : Fin (n + 2) → A)) =
      (barTermEquiv k A (n + 1)).symm (PiTensorProduct.tprod k
        (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → A) : Fin (n + 2) → A)) := by
  refine (barTermEquiv k A (n + 1)).injective ((barTermEquiv_smul k A (n + 1) _ _).trans ?_)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact outerFactors_tmul_mul_tprod_cons_snoc k A n a b x y v

/-- The element `1 ⊗ a ⊗ 1` of degree one of the two-sided bar resolution. -/
lemma barTermEquiv_symm_tprod_one_mid_one (a : A) :
    (barTermEquiv k A 2).symm (PiTensorProduct.tprod k ![1, a, 1]) = barOne k A 1 (a ⊗ₜ[k] 1) :=
  (barTermEquiv_symm_cons k A 1 1 ![a, 1]).trans
    (congrArg (ExtendScalars.mk _ _) (barTermEquiv_symm_tprod_pair a 1))

variable [Module.Projective k A]

/-- The augmentation of the two-sided bar resolution in degree zero. -/
lemma diagonalBarResolution_π_f_zero_apply (x : barResolutionObj (Algebra.TensorProduct.includeRight
      (R := k) (A := A) (B := A)).toRingHom (diagonalModule k A) 1) :
    ((diagonalBarResolution k A).π.f 0).hom x =
      (extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight
        (R := k) (A := A) (B := A)).toRingHom).barD (diagonalModule k A) 0 x :=
  congrArg (fun f : barResolutionObj _ (diagonalModule k A) 1 ⟶ diagonalModule k A ↦ f.hom x)
    (barResolutionAugmentation_f_zero _ (diagonalModule k A))

end Bar

/-- The first morphism $(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A}$ of the truncation triangle
sends, on $H^{-1}$, the class of `i` to the class of the cycle $1 \otimes i \otimes 1$ of the bar
complex of $\mathcal T_{R/A}$. -/
theorem homologyFunctor_map_conormalTruncationTriangle_mor₁ (i : P.ker) :
    (homologyFunctor _ (-1)).map (conormalTruncationTriangle P).mor₁
        ((homologyShiftSingleIso ((restrictScalars.{u, u, u}
          (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
            (ModuleCat.of R P.Cotangent))).inv (Algebra.Extension.Cotangent.mk i)) =
      (homologyFunctor _ (-1)).map ((t.truncGEπ (-1)).app (diagonalBaseChange P))
        ((diagonalBaseChangeHomologyIsoBarComplex P 1).inv (conormalHomologyClass P i)) := by
  have h₁ : (homologyShiftSingleIso ((restrictScalars.{u, u, u}
      (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
        (ModuleCat.of R P.Cotangent))).inv ≫
      (homologyFunctor _ (-1)).map (conormalTruncationTriangle P).mor₁ =
        (truncGEHomologyNegOneIso P).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      (homologyFunctor_map_twoStepTriangle_mor₁ (diagonalBaseChangeTruncGE P)
        (truncGEHomologyZeroIso P) (truncGEHomologyNegOneIso P)))
  have h₂ : (cotangentToHomology P ≫ (diagonalBaseChangeHomologyIsoBarComplex P 1).inv) ≫
      (homologyFunctor _ (-1)).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) =
        (truncGEHomologyNegOneIso P).inv := by
    rw [← diagonalBaseChangeHomologyNegOneIso_inv]
    exact (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      (map_truncGEπ_comp_truncGEHomologyNegOneIso_hom P))
  rw [← cotangentToHomology_mk]
  exact (ConcreteCategory.congr_hom h₁ _).trans (ConcreteCategory.congr_hom h₂ _).symm

/-- The composite $\mathcal T_{R/A} \to \tau^{\geq -1} \mathcal T_{R/A} \to R$ with the second
morphism of the truncation triangle sends, on $H^0$, the class of the element $1 \otimes 1$ of the
bar complex of $\mathcal T_{R/A}$ to `1`. -/
theorem homologyFunctor_map_conormalTruncationTriangle_mor₂
    (c : (diagonalBaseChangeBarComplex P).cycles 0)
    (hc : (diagonalBaseChangeBarComplex P).iCycles 0 c =
      ExtendScalars.mk (extensionTensorMap P) 1 (barZero k P.Ring 1)) :
    (singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R)
        ((homologyFunctor _ 0).map (conormalTruncationTriangle P).mor₂
          ((homologyFunctor _ 0).map ((t.truncGEπ (-1)).app (diagonalBaseChange P))
            ((diagonalBaseChangeHomologyIsoBarComplex P 0).inv
              ((diagonalBaseChangeBarComplex P).homologyπ 0 c)))) =
      (diagonalModuleEquiv k R).symm 1 := by
  have h₁ : (homologyFunctor _ 0).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) ≫
      (homologyFunctor _ 0).map (conormalTruncationTriangle P).mor₂ ≫
        (singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R) =
          (diagonalBaseChangeHomologyZeroIso P).hom :=
    (congrArg (_ ≫ ·) (homologyFunctor_map_twoStepTriangle_mor₂ (diagonalBaseChangeTruncGE P)
      (truncGEHomologyZeroIso P) (truncGEHomologyNegOneIso P))).trans
        (map_truncGEπ_comp_truncGEHomologyZeroIso_hom P)
  let F := extendScalars.{u, u, u} (extensionTensorMap P)
  let B := diagonalBarResolution k P.Ring
  have h₂ : (diagonalBaseChangeHomologyIsoBarComplex P 0).inv ≫
      (diagonalBaseChangeHomologyZeroIso P).hom =
        B.homologyZeroToObj F ≫ extendScalarsDiagonalModuleHom P :=
    (Iso.inv_comp_eq _).2 (diagonalBaseChangeHomologyZeroIso_hom P)
  have h₃ : (diagonalBaseChangeBarComplex P).homologyπ 0 ≫ B.homologyZeroToObj F =
      (diagonalBaseChangeBarComplex P).iCycles 0 ≫ F.map (B.π.f 0) :=
    B.homologyπ_comp_homologyZeroToObj F
  refine (ConcreteCategory.congr_hom h₁ _).trans ((ConcreteCategory.congr_hom h₂ _).trans
    ((congrArg (extendScalarsDiagonalModuleHom P).hom
      ((ConcreteCategory.congr_hom h₃ c).trans (congrArg (F.map (B.π.f 0)).hom hc))).trans ?_))
  have h₄ : (B.π.f 0).hom (barZero k P.Ring 1) = (diagonalModuleEquiv k P.Ring).symm 1 :=
    (diagonalBarResolution_π_f_zero_apply _).trans
      ((barD_zero_barZero k P.Ring 1).trans (congrArg _ (map_one _)))
  refine (congrArg (extendScalarsDiagonalModuleHom P).hom ((ExtendScalars.map_mk _ (B.π.f 0) 1
    (barZero k P.Ring 1)).trans (congrArg (ExtendScalars.mk (extensionTensorMap P) 1) h₄))).trans
      ((extendScalarsDiagonalModuleHom_mk P 1 _).trans ?_)
  rw [one_smul, AddEquiv.apply_symm_apply, map_one]

omit [Module.Projective k R] in
/-- The element $1 \otimes (x \otimes v \otimes y)$ of the tensored bar complex is the element
$\bar x \otimes v \otimes \bar y$ of $R \otimes_k A^{\otimes_k n} \otimes_k R$. -/
lemma extendDiagonalBarResolutionXIso_hom_mk (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring) :
    (extendDiagonalBarResolutionXIso n P).hom (ExtendScalars.mk (extensionTensorMap P) 1
        ((barTermEquiv k P.Ring (n + 1)).symm (PiTensorProduct.tprod k
          (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
      (outerTensorBimoduleEquiv k P.Ring R R n).symm
        ((algebraMap P.Ring R x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) :=
  extendTensorPowerBimoduleMapIso_hom_map_mk n _ _ x y v

omit [Module.Projective k R] in
/-- The identification of the homology of the bar complex with the cohomology of
$\mathcal T_{R/A}$, through `diagonalBaseChangeIsoExtend`. -/
lemma homologyExtendIso_inv_comp_map_diagonalBaseChangeIsoExtend (n : ℕ) :
    (homologyExtendIso (diagonalBaseChangeBarComplex P) n).inv ≫
        (homologyFunctor _ (-(n : ℤ))).map (diagonalBaseChangeIsoExtend P).inv =
      (diagonalBaseChangeHomologyIsoBarComplex P n).inv :=
  congrArg Iso.inv (Iso.ext (map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom P n) :
    (homologyFunctor _ (-(n : ℤ))).mapIso (diagonalBaseChangeIsoExtend P) ≪≫
      homologyExtendIso _ n = diagonalBaseChangeHomologyIsoBarComplex P n)

omit [Module.Projective k R] in
/-- The differential of the two-sided bar resolution on pure tensors. -/
lemma barTermEquiv_diagonalBarResolution_d (n : ℕ) (v : Fin (n + 3) → P.Ring) :
    barTermEquiv k P.Ring (n + 1) ((diagonalBarResolution k P.Ring).complex.d (n + 1) n
        ((barTermEquiv k P.Ring (n + 2)).symm (PiTensorProduct.tprod k v))) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v) :=
  (congrArg (fun f : barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
      (B := P.Ring)).toRingHom (diagonalModule k P.Ring) (n + 2) ⟶
        barResolutionObj _ (diagonalModule k P.Ring) (n + 1) ↦ barTermEquiv k P.Ring (n + 1) (f.hom
          ((barTermEquiv k P.Ring (n + 2)).symm (PiTensorProduct.tprod k v))))
    (barResolution_d _ (diagonalModule k P.Ring) n)).trans (barTermEquiv_barD k P.Ring (n + 1) v)

omit [Module.Projective k R] in
/-- The augmentation of the two-sided bar resolution on pure tensors. -/
lemma diagonalBarResolution_π_f_zero_tprod (a b : P.Ring) :
    diagonalModuleEquiv k P.Ring ((diagonalBarResolution k P.Ring).π.f 0
      ((barTermEquiv k P.Ring 1).symm (PiTensorProduct.tprod k ![a, b]))) = a * b := by
  have h : ((diagonalBarResolution k P.Ring).π.f 0).hom ((barTermEquiv k P.Ring 1).symm
      (PiTensorProduct.tprod k ![a, b])) =
        (a ⊗ₜ[k] (1 : P.Ring)) • (diagonalModuleEquiv k P.Ring).symm b :=
    (diagonalBarResolution_π_f_zero_apply _).trans ((congrArg
      ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
        (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 0).hom
          (barTermEquiv_symm_tprod_pair a b)).trans (extendRestrictScalarsAdj_barD_zero_mk _ _ _ _))
  refine (congrArg (diagonalModuleEquiv k P.Ring) h).trans ((diagonalModuleEquiv_smul _ _).trans ?_)
  rw [AddEquiv.apply_symm_apply, Algebra.TensorProduct.lmul'_apply_tmul, _root_.mul_one]

omit [Module.Projective k R] in
/-- The elements of the term in degree `n` of the tensored bar complex as tensors in
$(R \otimes_k A^{\otimes_k n}) \otimes_k R$. -/
def diagonalBaseChangeBarTermEquiv (n : ℕ) :
    (diagonalBaseChangeBarComplex P).X n ≃+ (R ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R :=
  (extendDiagonalBarResolutionXIso n P).toLinearEquiv.toAddEquiv.trans
    (outerTensorBimoduleEquiv k P.Ring R R n)

omit [Module.Projective k R] in
/-- The element $1 \otimes (x \otimes v \otimes y)$ of the tensored bar complex is the tensor
$\bar x \otimes v \otimes \bar y$. -/
lemma diagonalBaseChangeBarTermEquiv_mk (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring) :
    diagonalBaseChangeBarTermEquiv P n (ExtendScalars.mk (extensionTensorMap P) 1
        ((barTermEquiv k P.Ring (n + 1)).symm (PiTensorProduct.tprod k
          (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
      (algebraMap P.Ring R x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y :=
  (congrArg (outerTensorBimoduleEquiv k P.Ring R R n)
    (extendDiagonalBarResolutionXIso_hom_mk P n x y v)).trans (AddEquiv.apply_symm_apply _ _)

omit [Module.Projective k R] in
/-- The action of `R ⊗[k] R` on the outer factors of the terms of the tensored bar complex. -/
lemma tmul_smul_diagonalBaseChangeBarTermEquiv_symm (n : ℕ) (b c x y : R) (w : ⨂[k]^n P.Ring) :
    (b ⊗ₜ[k] c) • (diagonalBaseChangeBarTermEquiv P n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
      (diagonalBaseChangeBarTermEquiv P n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y)) := by
  let f := (extendDiagonalBarResolutionXIso n P).toLinearEquiv
  refine f.injective ((map_smul f _ _).trans ((congrArg ((b ⊗ₜ[k] c) • ·)
    (f.apply_symm_apply _)).trans (Eq.trans ?_ (f.apply_symm_apply _).symm)))
  exact (outerTensorBimoduleEquiv k P.Ring R R n).injective
    ((outerTensorBimoduleEquiv_tmul_smul n b x c y w).trans (AddEquiv.apply_symm_apply _ _).symm)

/-- The truncation triangle with $\theta_{R/A}$ as its third morphism, up to
`M⟦2⟧ ≅ M⟦1⟧⟦1⟧`, is distinguished. -/
private lemma conormalConnectingHom_distinguished :
    Triangle.mk (conormalTruncationTriangle P).mor₁ (conormalTruncationTriangle P).mor₂
      (conormalConnectingHom P ≫ (shiftFunctorAdd'
        (DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) (1 : ℤ) 1 2 (by lia)).hom.app _) ∈
          distTriang _ := by
  have h : conormalConnectingHom P ≫ (shiftFunctorAdd'
      (DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) (1 : ℤ) 1 2 (by lia)).hom.app _ =
        (conormalTruncationTriangle P).mor₃ :=
    (Iso.eq_comp_inv ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} (R ⊗[k] R)))
      (1 : ℤ) 1 2 (by lia)).app (conormalBimodule P))).1 (conormalConnectingHom_eq P)
  exact h ▸ conormalTruncationTriangle_distinguished P

/-- In degree zero, the composite $\mathcal T_{R/A} \to \tau^{\geq -1} \mathcal T_{R/A} \to R$ sends
the class of the element $1 \otimes 1$ of the bar complex to `1`. -/
private lemma homologyFunctor_map_truncGEπ_comp_mor₂ (c : (diagonalBaseChangeBarComplex P).cycles 0)
    (hc : (diagonalBaseChangeBarComplex P).iCycles 0 c = ExtendScalars.mk (extensionTensorMap P) 1
      ((barTermEquiv k P.Ring 1).symm (PiTensorProduct.tprod k ![1, 1]))) :
    (singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R)
        ((homologyFunctor _ 0).map ((diagonalBaseChangeIsoExtend P).inv ≫
            (t.truncGEπ (-1)).app _ ≫ (conormalTruncationTriangle P).mor₂)
          ((homologyExtendIso (diagonalBaseChangeBarComplex P) 0).inv
            ((diagonalBaseChangeBarComplex P).homologyπ 0 c))) =
      (diagonalModuleEquiv k R).symm 1 := by
  refine Eq.trans ?_ (homologyFunctor_map_conormalTruncationTriangle_mor₂ P c
    (hc.trans (congrArg (ExtendScalars.mk (extensionTensorMap P) 1)
      (barTermEquiv_symm_tprod_pair 1 1))))
  let σ := (singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R)
  refine (congrArg σ
    (ConcreteCategory.congr_hom ((homologyFunctor _ 0).map_comp _ _) _)).trans ?_
  refine (congrArg σ (ConcreteCategory.congr_hom ((homologyFunctor _ 0).map_comp
    ((t.truncGEπ (-1)).app (diagonalBaseChange P)) (conormalTruncationTriangle P).mor₂)
      ((homologyFunctor _ 0).map (diagonalBaseChangeIsoExtend P).inv _))).trans ?_
  exact congrArg (fun z ↦ σ
    ((homologyFunctor _ 0).map (conormalTruncationTriangle P).mor₂
      ((homologyFunctor _ 0).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)) z)))
        (ConcreteCategory.congr_hom
          (homologyExtendIso_inv_comp_map_diagonalBaseChangeIsoExtend P 0)
            ((diagonalBaseChangeBarComplex P).homologyπ 0 c))

/-- In degree minus one, the morphism $\mathcal T_{R/A} \to \tau^{\geq -1} \mathcal T_{R/A}$ sends
the class of the cycle $1 \otimes i \otimes 1$ of the bar complex to the image of the class of `i`
under the first morphism of the truncation triangle. -/
private lemma homologyFunctor_map_truncGEπ_conormalCycle (i : P.ker)
    (c : (diagonalBaseChangeBarComplex P).cycles 1)
    (hc : (diagonalBaseChangeBarComplex P).iCycles 1 c = ExtendScalars.mk (extensionTensorMap P) 1
      ((barTermEquiv k P.Ring 2).symm (PiTensorProduct.tprod k ![1, i, 1]))) :
    (homologyFunctor _ (-1)).map ((diagonalBaseChangeIsoExtend P).inv ≫ (t.truncGEπ (-1)).app _)
        ((homologyExtendIso (diagonalBaseChangeBarComplex P) 1).inv
          ((diagonalBaseChangeBarComplex P).homologyπ 1 c)) =
      (homologyFunctor _ (-1)).map (conormalTruncationTriangle P).mor₁
        ((homologyShiftSingleIso ((restrictScalars.{u, u, u}
          (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
            (ModuleCat.of R P.Cotangent))).inv (Algebra.Extension.Cotangent.mk i)) := by
  refine Eq.trans ?_ (homologyFunctor_map_conormalTruncationTriangle_mor₁ P i).symm
  have h : conormalHomologyClass P i = (diagonalBaseChangeBarComplex P).homologyπ 1 c :=
    (conormalHomologyClass_eq P i).trans <|
      HomologicalComplex.moduleCatHomologyClass_eq_homologyπ _ _ _ _ _ _ _ c
        (hc.trans ((congrArg (ExtendScalars.mk (extensionTensorMap P) 1)
          (barTermEquiv_symm_tprod_one_mid_one (i : P.Ring))).trans
            ((coe_conormalCycleKer P i).trans (conormalCycle_eq P i)).symm))
  rw [h]
  refine (ConcreteCategory.congr_hom ((homologyFunctor _ (-1)).map_comp _ _) _).trans ?_
  exact congrArg ((homologyFunctor _ (-1)).map ((t.truncGEπ (-1)).app (diagonalBaseChange P)))
    (ConcreteCategory.congr_hom (homologyExtendIso_inv_comp_map_diagonalBaseChangeIsoExtend P 1)
      ((diagonalBaseChangeBarComplex P).homologyπ 1 c))

/-- **Remark 4.3** (`rmk:bar_notation`), the two-sided bar resolution, the truncation triangle and
the morphism $\theta_{R/A}$, on elements.

There is a resolution `K` of the diagonal bimodule `A` whose term in degree `n` is
$A^{\otimes_k (n + 2)}$, with `A ⊗[k] A` acting on the two outer factors, with the differential
$$a_0 \otimes \dots \otimes a_{n + 2} \mapsto
\sum_{j = 0}^{n + 1} (-1)^j\, a_0 \otimes \dots \otimes a_j a_{j + 1} \otimes \dots
\otimes a_{n + 2}$$
and the augmentation $a \otimes b \mapsto ab$; its terms are free if `A` is free over `k`.  The term
in degree `n` of the complex $L = (R \otimes_k R) \otimes_{A \otimes_k A} K$ is
$R \otimes_k A^{\otimes_k n} \otimes_k R$, with `R ⊗[k] R` acting on the outer factors.  There
are an isomorphism of $\mathcal T_{R/A}$ with `L` in `D(R ⊗[k] R)` and a distinguished triangle
$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A} \to R \xrightarrow{\theta_{R/A}} (I / I^2)[2]$
such that $\mathcal T_{R/A} \to R$ sends the class of $1 \otimes 1$ in $H^0$ to `1`, and such that
$(I / I^2)[1] \to \tau^{\geq -1} \mathcal T_{R/A}$ sends in $H^{-1}$ the class of `i` to the class
of the cycle $1 \otimes i \otimes 1$.

Source statement: "We describe this object using the two-sided bar resolution of $A$ […].  Indeed,
under the bar complex description, the class of $i\in I$ is represented by the cycle $1\otimes
i\otimes1$. […] Since $\mathcal{T}_{R/A}$ has no positive cohomology, the standard truncation
triangle gives a connecting morphism $\theta_{R/A}$ in $D(R\otimes_k R)$: […]."

As $H^0$ is generated by the class of $1 \otimes 1$ and `R` is generated by `1` over `R ⊗[k] R`,
these conditions determine the two maps on cohomology. -/
@[paper Lan26l "rmk:bar_notation" "(characterization of the triangle)"]
theorem exists_barComplex_conormalTruncationTriangle :
    ∃ (K : ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ n, K.X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (π : K ⟶ (ChainComplex.single₀ _).obj (diagonalModule k P.Ring)),
      (∀ (n : ℕ) (a b x y : P.Ring) (v : Fin n → P.Ring),
        (a ⊗ₜ[k] b) • (e n).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
          (e n).symm (PiTensorProduct.tprod k
            (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → P.Ring) :
              Fin (n + 2) → P.Ring))) ∧
      (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
        e n (K.d (n + 1) n ((e (n + 1)).symm (PiTensorProduct.tprod k v))) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v)) ∧
      (∀ a b : P.Ring, (π.f 0 ((e 0).symm (PiTensorProduct.tprod k ![a, b])) : P.Ring) = a * b) ∧
      QuasiIso π ∧ (Module.Free k P.Ring → ∀ n, Module.Free (P.Ring ⊗[k] P.Ring) (K.X n)) ∧
      let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      (∃ f : ∀ n, L.X n ≃+ (R ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R,
        (∀ (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring),
          f n ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app (K.X n)
              ((e n).symm (PiTensorProduct.tprod k
                (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
            (algebraMap P.Ring R x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) ∧
        ∀ (n : ℕ) (b c x y : R) (w : ⨂[k]^n P.Ring),
          (b ⊗ₜ[k] c) • (f n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
            (f n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y))) ∧
      ∃ (β : diagonalBaseChange P ≅ Q.obj (L.extend ComplexShape.embeddingDownNat))
        (p : (conormalBimodule P)⟦(1 : ℤ)⟧ ⟶ diagonalBaseChangeTruncGE P)
        (q : diagonalBaseChangeTruncGE P ⟶ diagonal k R),
        Triangle.mk p q (conormalConnectingHom P ≫ (shiftFunctorAdd'
          (DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) (1 : ℤ) 1 2 one_add_one_eq_two).hom.app _) ∈
            distTriang _ ∧
        (∀ c : L.cycles 0,
          L.iCycles 0 c = (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
            (K.X 0) ((e 0).symm (PiTensorProduct.tprod k ![1, 1])) →
          ((singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R)
            ((homologyFunctor _ 0).map (β.inv ≫ (t.truncGEπ (-1)).app _ ≫ q)
              ((homologyExtendIso L 0).inv (L.homologyπ 0 c))) : R) = (1 : R)) ∧
        ∀ (i : P.ker) (c : L.cycles 1),
          L.iCycles 1 c = (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
            (K.X 1) ((e 1).symm (PiTensorProduct.tprod k ![1, i, 1])) →
          (homologyFunctor _ (-1)).map (β.inv ≫ (t.truncGEπ (-1)).app _)
              ((homologyExtendIso L 1).inv (L.homologyπ 1 c)) =
            (homologyFunctor _ (-1)).map p ((homologyShiftSingleIso ((restrictScalars.{u, u, u}
              (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
                (ModuleCat.of R P.Cotangent))).inv (Algebra.Extension.Cotangent.mk i)) := by
  exact ⟨(diagonalBarResolution k P.Ring).complex, fun n ↦ barTermEquiv k P.Ring (n + 1),
    (diagonalBarResolution k P.Ring).π, tmul_smul_barTermEquiv_symm,
    barTermEquiv_diagonalBarResolution_d P, diagonalBarResolution_π_f_zero_tprod P,
    (diagonalBarResolution k P.Ring).quasiIso, fun _ ↦ free_diagonalBarResolution_X k P.Ring,
    ⟨diagonalBaseChangeBarTermEquiv P, fun n x y v ↦
      (congrArg (diagonalBaseChangeBarTermEquiv P n) (ExtendScalars.unit_app_apply _ _)).trans
        (diagonalBaseChangeBarTermEquiv_mk P n x y v),
      tmul_smul_diagonalBaseChangeBarTermEquiv_symm P⟩,
    diagonalBaseChangeIsoExtend P, (conormalTruncationTriangle P).mor₁,
    (conormalTruncationTriangle P).mor₂, conormalConnectingHom_distinguished P,
    fun c hc ↦ homologyFunctor_map_truncGEπ_comp_mor₂ P c
      (hc.trans (ExtendScalars.unit_app_apply _ _)),
    fun i c hc ↦ homologyFunctor_map_truncGEπ_conormalCycle P i c
      (hc.trans (ExtendScalars.unit_app_apply _ _))⟩

end DCAG.CompleteIntersection
