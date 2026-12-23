/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.ExtensionBarResolution
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# The cohomology of the base change of the diagonal bimodule and Tor

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R` with `A = P.Ring`, with `A` and `R` projective over `k`.
This file identifies the cohomology of
$\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$ with
$\operatorname{Tor}^A_n(R, R)$, following [Lan26l, Remark 4.3]: the two-sided bar resolution of
`A` tensored over its right `A`-action with `R` is a resolution of `R` by projective left
`A`-modules, and tensoring this resolution over the left `A`-action with `R` gives the complex
computing $\mathcal T_{R/A}$.

## Main definitions

* `FourierMukai.CompleteIntersection.extensionBarResolutionRestrict`: the resolution of `R` by
  projective `A`-modules.
* `FourierMukai.CompleteIntersection.diagonalBaseChangeHomologyIsoTor`: the isomorphism
  $H^{-n}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_n(R, R)$ of `A`-modules.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

open RingTheory.TorIndependence

open ModuleCat

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The identity of `A ⊗[k] T`, as an `A`-linear equivalence from `A ⊗[k] T` with its standard
`A`-module structure to `A ⊗[k] T` with `A` acting through the first inclusion. -/
def tensorRestrictIncludeLeft (A T : Type u) [CommRing A] [CommRing T] [Algebra k A]
    [Algebra k T] :
    (A ⊗[k] T) ≃ₗ[A] (restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] T)).obj
        (ModuleCat.of (A ⊗[k] T) (A ⊗[k] T)) :=
  AddEquiv.toLinearEquiv
    (M₂ := (restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] T)).obj
        (ModuleCat.of (A ⊗[k] T) (A ⊗[k] T)))
    (AddEquiv.refl (A ⊗[k] T)) fun a x ↦ Algebra.smul_def a x

/-- If `T` is projective over `k`, then `A ⊗[k] T` is projective over `A` acting through the
first inclusion. -/
instance instProjectiveRestrictScalarsIncludeLeft (A T : Type u) [CommRing A] [CommRing T]
    [Algebra k A] [Algebra k T] [Module.Projective k T] :
    Projective ((restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] T)).obj
        (ModuleCat.of (A ⊗[k] T) (A ⊗[k] T))) :=
  have := Module.Projective.of_equiv (tensorRestrictIncludeLeft (k := k) A T)
  ModuleCat.projective_of_categoryTheory_projective _

/-- The underlying additive group of `R` as a module over `A ⊗[k] R` is `R`. -/
def extensionModuleEquiv : extensionModule P ≃+ R :=
  diagonalModuleEquiv k R

lemma extensionModuleEquiv_smul (x : P.Ring ⊗[k] R) (m : extensionModule P) :
    extensionModuleEquiv P (x • m) =
      Algebra.TensorProduct.lmul' k (S := R) (extensionTensorLeft P x) *
        extensionModuleEquiv P m :=
  rfl

lemma extensionModuleEquiv_includeLeft_smul (a : P.Ring) (m : extensionModule P) :
    extensionModuleEquiv P
        ((Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) a • m) =
      a • extensionModuleEquiv P m := by
  rw [extensionModuleEquiv_smul, Algebra.smul_def]
  simp

/-- The module `R` over `A ⊗[k] R`, restricted to `A` along the first inclusion, is the
`A`-module `R`. -/
def extensionModuleRestrictIso :
    (restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).obj
        (extensionModule P) ≅ ModuleCat.of P.Ring R :=
  LinearEquiv.toModuleIso (X₂ := ModuleCat.of P.Ring R)
    (AddEquiv.toLinearEquiv
      (M := (restrictScalars.{u, u, u}
        (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).obj
          (extensionModule P))
      (extensionModuleEquiv P) (extensionModuleEquiv_includeLeft_smul P))

variable [Module.Projective k P.Ring] [Module.Projective k R]

/-- The bar resolution of `R` over `A ⊗[k] R`, as a resolution of `R` by projective
`A`-modules: `A ⊗[k] R` is projective over `A` when `R` is projective over `k`. -/
def extensionBarResolutionRestrict :
    ProjectiveResolution ((restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).obj
        (extensionModule P)) :=
  have := preservesProjectiveObjects_restrictScalars
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)
  (restrictScalars.{u, u, u}
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).mapProjectiveResolution
      (extensionBarResolution P)

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- For an `A ⊗[k] A`-module `X`, the `A`-modules `R ⊗[A] ((A ⊗[k] R) ⊗[A ⊗[k] A] X)` and
`(R ⊗[k] R) ⊗[A ⊗[k] A] X` are isomorphic, naturally in `X`: tensoring over the left `A`-action
with `R` is the base change of modules along the pushout square `A → A ⊗[k] R`, `R → R ⊗[k] R`
(`ModuleCat.extendScalarsBaseChangeIso`). -/
def extendScalarsTensorLeftIso :
    extendScalars.{u, u, u} (extensionTensorRight P) ⋙
        restrictScalars.{u, u, u}
          (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) ⋙
        tensorLeft (ModuleCat.of P.Ring R) ≅
      extendScalars.{u, u, u} (extensionTensorMap P) ⋙
        restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)) :=
  Functor.isoWhiskerLeft (extendScalars.{u, u, u} (extensionTensorRight P))
      (Functor.isoWhiskerLeft _ (tensorLeftIsoExtendRestrictScalars P.Ring R).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (extendScalarsBaseChangeIso
          (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)
          (IsScalarTower.toAlgHom k P.Ring R).toRingHom (extensionTensorLeft P)
          (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)
          (CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R)))
          (restrictScalars.{u, u, u} (algebraMap P.Ring R)) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (restrictScalarsComp'.{u} (algebraMap P.Ring R)
          (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)
          (algebraMap P.Ring (R ⊗[k] R)) Algebra.TensorProduct.algebraMap_def).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((extendScalarsComp (extensionTensorRight P)
        (extensionTensorLeft P)).symm ≪≫
      eqToIso (congrArg extendScalars.{u, u, u} (extensionTensorLeft_comp_extensionTensorRight P)))
      (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)))

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The isomorphism `extendScalarsTensorLeftIso` sends `1 ⊗ (1 ⊗ x)` to `1 ⊗ x`. -/
lemma extendScalarsTensorLeftIso_hom_app_one_tmul (X : ModuleCat.{u} (P.Ring ⊗[k] P.Ring))
    (x : X) :
    (extendScalarsTensorLeftIso P).hom.app X
      ((1 : R) ⊗ₜ[P.Ring] (ExtendScalars.mk (extensionTensorRight P) 1 x :
        (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
          P.Ring →+* P.Ring ⊗[k] R)).obj ((extendScalars.{u, u, u}
            (extensionTensorRight P)).obj X))) =
      ExtendScalars.mk (extensionTensorMap P) 1 x := by
  have ha := tensorLeftIsoExtendRestrictScalars_inv_app_tmul P.Ring R
    ((restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
      P.Ring →+* P.Ring ⊗[k] R)).obj ((extendScalars.{u, u, u} (extensionTensorRight P)).obj X))
    1 (ExtendScalars.mk (extensionTensorRight P) 1 x)
  have hb := extendScalarsBaseChangeIso_hom_app_mk
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)
    (IsScalarTower.toAlgHom k P.Ring R).toRingHom (extensionTensorLeft P)
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)
    (CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R))
    ((extendScalars.{u, u, u} (extensionTensorRight P)).obj X) 1
    (ExtendScalars.mk (extensionTensorRight P) 1 x)
  have hc := extendScalarsComp_inv_app_mk_one (extensionTensorRight P) (extensionTensorLeft P) X x
  have hd := eqToHom_extendScalars_app_mk (extensionTensorLeft_comp_extensionTensorRight P) X 1 x
  simp only [extendScalarsTensorLeftIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, eqToIso.hom]
  rw [ha]
  exact (congrArg _ (hb.trans (congrArg (fun w ↦ ExtendScalars.mk (extensionTensorLeft P) w
    (ExtendScalars.mk (extensionTensorRight P) 1 x)) (map_one _)))).trans
      ((congrArg _ hc).trans hd)

/-- The cohomology of $\mathcal T_{R/A}$ in degree `-n` is the homology in degree `n` of the
two-sided bar resolution of `A` tensored with `R ⊗[k] R` over `A ⊗[k] A`, by AxiomMath's
`RingTheory.TorIndependence.singleDerivedExtensionIsoLeftDerivedOfResolution`. -/
def diagonalBaseChangeHomologyIsoBarComplex (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P) ≅
      (((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        (diagonalBarResolution k P.Ring).complex).homology n :=
  singleDerivedExtensionIsoLeftDerivedOfResolution.{u, u + 1} (extensionTensorMap P)
      (diagonalBarResolution k P.Ring) n ≪≫
    (isoLeftDerivedObjHomology (extensionTensorMap P) (diagonalBarResolution k P.Ring) n).symm

/-- For an extension `A → R` of `k`-algebras with `A` and `R` projective over `k`, the
cohomology of $\mathcal T_{R/A}$ in degree `-n`, as an `A`-module through the first factor, is
$\operatorname{Tor}^A_n(R, R)$: the two-sided bar resolution of `A` tensored over its right
action with `R` is a resolution of `R` by projective `A`-modules, and tensoring it over `A`
with `R` gives the complex that computes $\mathcal T_{R/A}$. -/
def diagonalBaseChangeHomologyIsoTor (n : ℕ) :
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
        ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P)) ≅
      ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R) :=
  (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapIso
      (diagonalBaseChangeHomologyIsoBarComplex P n) ≪≫
    (((((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
      (diagonalBarResolution k P.Ring).complex).sc n).mapHomologyIso
        (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)))).symm ≪≫
    (HomologicalComplex.homologyMapIso ((NatIso.mapHomologicalComplex
      (extendScalarsTensorLeftIso P) (ComplexShape.down ℕ)).app
        (diagonalBarResolution k P.Ring).complex) n).symm ≪≫
    ((extensionBarResolutionRestrict P).isoLeftDerivedObj
      (tensorLeft (ModuleCat.of P.Ring R)) n).symm ≪≫
    ((tensorLeft (ModuleCat.of P.Ring R)).leftDerived n).mapIso (extensionModuleRestrictIso P)

end FourierMukai.CompleteIntersection
