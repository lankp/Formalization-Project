/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.MonoidalExtendScalarsBaseChange
public import Preliminaries.HomologicalAlgebra.ProjectiveResolution.LeftDerived
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ExtensionBarResolution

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

* `DCAG.CompleteIntersection.extensionBarResolutionRestrict`: the resolution of `R` by
  projective `A`-modules.
* `DCAG.CompleteIntersection.diagonalBaseChangeBarComplex`: the tensored bar complex.
* `DCAG.CompleteIntersection.diagonalBaseChangeHomologyIsoBarComplex`: the cohomology of
  $\mathcal T_{R/A}$ as the homology of the tensored bar complex.
* `DCAG.CompleteIntersection.diagonalBaseChangeHomologyZeroIso`:
  $H^0(\mathcal T_{R/A}) \cong R$, the diagonal bimodule.
* `DCAG.CompleteIntersection.diagonalBaseChangeHomologyIsoTor`: the isomorphism
  $H^{-n}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_n(R, R)$ of `A`-modules.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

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

/-- An element of `A ⊗[k] R` acts on the module `R` as the multiplication by its image under
`A ⊗[k] R → R ⊗[k] R → R`. -/
lemma extensionModuleEquiv_smul (x : P.Ring ⊗[k] R) (m : extensionModule P) :
    extensionModuleEquiv P (x • m) =
      Algebra.TensorProduct.lmul' k (S := R) (extensionTensorLeft P x) *
        extensionModuleEquiv P m :=
  rfl

/-- The action of `A` on the `A ⊗[k] R`-module `R` through the left factor is the action of `A` on
the algebra `R`. -/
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

/-- The isomorphism between `R`, restricted from `A ⊗[k] R` to `A`, and the `A`-module `R` is
`extensionModuleEquiv P` on elements. -/
@[simp]
lemma extensionModuleRestrictIso_hom_apply (m : extensionModule P) :
    (extensionModuleRestrictIso P).hom m = extensionModuleEquiv P m :=
  rfl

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
(`ModuleCat.extendScalarsTensorLeftIso`). -/
def extendScalarsTensorLeftIso :
    extendScalars.{u, u, u} (extensionTensorRight P) ⋙
        restrictScalars.{u, u, u}
          (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) ⋙
        tensorLeft (ModuleCat.of P.Ring R) ≅
      extendScalars.{u, u, u} (extensionTensorMap P) ⋙
        restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)) :=
  ModuleCat.extendScalarsTensorLeftIso
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) (extensionTensorLeft P)
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R) (extensionTensorRight P)
    (extensionTensorLeft_comp_extensionTensorRight P)
    (isPushout_extensionTensorLeft P)
    Algebra.TensorProduct.algebraMap_def

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The isomorphism is the case of `ModuleCat.extendScalarsTensorLeftIso` for the pushout square
`isPushout_extensionTensorLeft`. -/
lemma extendScalarsTensorLeftIso_eq : extendScalarsTensorLeftIso P =
    ModuleCat.extendScalarsTensorLeftIso
      (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) (extensionTensorLeft P)
      (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R) (extensionTensorRight P)
      (extensionTensorLeft_comp_extensionTensorRight P) (isPushout_extensionTensorLeft P)
      Algebra.TensorProduct.algebraMap_def :=
  rfl

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The isomorphism `extendScalarsTensorLeftIso` sends `1 ⊗ (1 ⊗ x)` to `1 ⊗ x`. -/
lemma extendScalarsTensorLeftIso_hom_app_one_tmul (X : ModuleCat.{u} (P.Ring ⊗[k] P.Ring))
    (x : X) :
    (extendScalarsTensorLeftIso P).hom.app X
      ((1 : R) ⊗ₜ[P.Ring] (ExtendScalars.mk (extensionTensorRight P) 1 x :
        (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
          P.Ring →+* P.Ring ⊗[k] R)).obj ((extendScalars.{u, u, u}
            (extensionTensorRight P)).obj X))) =
      ExtendScalars.mk (extensionTensorMap P) 1 x :=
  hom_app_one_tmul_of_eq_extendScalarsTensorLeftIso
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R) (extensionTensorLeft P)
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R) (extensionTensorRight P)
    (extensionTensorLeft_comp_extensionTensorRight P)
    (isPushout_extensionTensorLeft P)
    Algebra.TensorProduct.algebraMap_def (extendScalarsTensorLeftIso P) rfl rfl rfl X x

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The two-sided bar resolution of `A` tensored with `R ⊗[k] R` over `A ⊗[k] A`: the chain
complex of `R ⊗[k] R`-modules that computes $\mathcal T_{R/A}$, with `(R ⊗[k] R) ⊗[A ⊗[k] A] Bₙ` in
degree `n` for the terms `Bₙ` of the bar resolution, in the role of
$R \otimes_k A^{\otimes_k n} \otimes_k R$. -/
def diagonalBaseChangeBarComplex : ChainComplex (ModuleCat.{u} (R ⊗[k] R)) ℕ :=
  ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
    (ModuleCat.barResolution (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
      (B := P.Ring)).toRingHom (diagonalModule k P.Ring))

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The differentials of the tensored bar complex are the extensions of scalars to `R ⊗[k] R` of
those of the two-sided bar resolution of `A`. -/
lemma diagonalBaseChangeBarComplex_d (i j : ℕ) :
    (diagonalBaseChangeBarComplex P).d i j =
      (extendScalars.{u, u, u} (extensionTensorMap P)).map
        ((ModuleCat.barResolution (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
          (B := P.Ring)).toRingHom (diagonalModule k P.Ring)).d i j) :=
  rfl

/-- The isomorphism of complexes of `A`-modules between `R ⊗[A] Q`, for `Q` the bar resolution
of `R`, and the two-sided bar resolution of `A` tensored with `R ⊗[k] R`. -/
def tensorBarComplexIso :
    (((tensoringLeft (ModuleCat.{u} P.Ring)).obj (ModuleCat.of P.Ring R)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (extensionBarResolutionRestrict P).complex ≅
      ((restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapHomologicalComplex _).obj
        (diagonalBaseChangeBarComplex P) :=
  (NatIso.mapHomologicalComplex (extendScalarsTensorLeftIso P) (ComplexShape.down ℕ)).app
    (diagonalBarResolution k P.Ring).complex

/-- The cohomology of $\mathcal T_{R/A}$ in degree `-n` is the homology in degree `n` of the
two-sided bar resolution of `A` tensored with `R ⊗[k] R` over `A ⊗[k] A`: the composite of
`diagonalBaseChangeIsoBarComplex`, the homology of a complex in the derived category, and the
identification of the homology of a chain complex with that of its extension to a cochain
complex (AxiomMath's `HomologicalComplex.mapHomologicalComplexExtendIso` and Mathlib's
`HomologicalComplex.extendHomologyIso`). -/
def diagonalBaseChangeHomologyIsoBarComplex (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P) ≅
      (((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        (diagonalBarResolution k P.Ring).complex).homology n :=
  (DerivedCategory.homologyFunctor _ (-(n : ℤ))).mapIso (diagonalBaseChangeIsoBarComplex P) ≪≫
    (DerivedCategory.homologyFunctorFactors _ (-(n : ℤ))).app _ ≪≫
    HomologicalComplex.homologyMapIso
      (HomologicalComplex.mapHomologicalComplexExtendIso
        (extendScalars.{u, u, u} (extensionTensorMap P))
        (diagonalBarResolution k P.Ring).complex ComplexShape.embeddingDownNat).symm
      (-(n : ℤ)) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f n)

omit [Module.Projective k R] in
/-- For a presentation `A → R` with `A` projective over `k`, the isomorphism from the cohomology of
`R ⊗ᴸ_A R` in degree `-n` to the homology of the tensored bar complex in degree `n` is induced by
the isomorphism of the object with this complex, regarded as a cochain complex in nonpositive
degrees. -/
lemma diagonalBaseChangeHomologyIsoBarComplex_hom (n : ℕ) :
    (diagonalBaseChangeHomologyIsoBarComplex P n).hom =
      (DerivedCategory.homologyFunctor _ (-(n : ℤ))).map (diagonalBaseChangeIsoBarComplex P).hom ≫
        (DerivedCategory.homologyFunctorFactors _ (-(n : ℤ))).hom.app _ ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.mapHomologicalComplexExtendIso
            (extendScalars.{u, u, u} (extensionTensorMap P))
            (diagonalBarResolution k P.Ring).complex ComplexShape.embeddingDownNat).inv
          (-(n : ℤ)) ≫
        (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat
          (ComplexShape.embeddingDownNat_f n)).hom :=
  rfl

/-- **Remark 4.3** (`rmk:bar_notation`), degree zero: multiplication induces an isomorphism
$H^0(\mathcal T_{R/A}) \cong R$ of `R ⊗[k] R`-modules, where `R` is the diagonal bimodule.

Source statement: "In degree zero, multiplication induces an isomorphism
$H^0(\mathcal{T}_{R/A}) \cong R\otimes_A R \cong R$ of $R\otimes_k R$-modules where $R$ has its
diagonal bimodule structure."

Here `k` is a commutative ring and `A` is projective over `k`, which holds over a field.  The
isomorphism is the composite of `diagonalBaseChangeHomologyIsoBarComplex` in degree `0`, the
augmentation of the tensored bar complex and the isomorphism
`(R ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R`, `x ⊗ a ↦ x • a`. -/
@[paper Lan26l "rmk:bar_notation" "(degree zero)"]
def diagonalBaseChangeHomologyZeroIso :
    (DerivedCategory.homologyFunctor _ 0).obj (diagonalBaseChange P) ≅ diagonalModule k R :=
  diagonalBaseChangeHomologyIsoBarComplex P 0 ≪≫
    asIso ((diagonalBarResolution k P.Ring).homologyZeroToObj
      (extendScalars.{u, u, u} (extensionTensorMap P))) ≪≫
    asIso (extendScalarsDiagonalModuleHom P)

omit [Module.Projective k R] in
/-- For a presentation `A → R` with `A` projective over `k`, the isomorphism from `H⁰` of `R ⊗ᴸ_A R`
to the diagonal bimodule `R` is the identification with the homology of the tensored bar complex in
degree zero, followed by the map induced by the augmentation and by the homomorphism from the
extension of scalars of the diagonal bimodule `A` to `R`. -/
lemma diagonalBaseChangeHomologyZeroIso_hom :
    (diagonalBaseChangeHomologyZeroIso P).hom =
      (diagonalBaseChangeHomologyIsoBarComplex P 0).hom ≫
        (diagonalBarResolution k P.Ring).homologyZeroToObj
          (extendScalars.{u, u, u} (extensionTensorMap P)) ≫
        extendScalarsDiagonalModuleHom P :=
  rfl

/-- For an extension `A → R` of `k`-algebras with `A` and `R` projective over `k`, the
cohomology of $\mathcal T_{R/A}$ in degree `-n`, as an `A`-module through the first factor, is
$\operatorname{Tor}^A_n(R, R)$. -/
def diagonalBaseChangeHomologyIsoTor (n : ℕ) :
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
        ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P)) ≅
      ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R) :=
  (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).mapIso
      (diagonalBaseChangeHomologyIsoBarComplex P n) ≪≫
    (extensionBarResolutionRestrict P).mapHomologyIsoLeftDerivedObj (tensorBarComplexIso P) n ≪≫
    ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).mapIso
      (extensionModuleRestrictIso P)

/-- The isomorphism with Tor is the composite of the comparison with the bar complex, the
computation of Tor by the bar resolution of `R` and the identification of its augmentation. -/
lemma diagonalBaseChangeHomologyIsoTor_hom (n : ℕ) : (diagonalBaseChangeHomologyIsoTor P n).hom =
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).map
        (diagonalBaseChangeHomologyIsoBarComplex P n).hom ≫
      ((extensionBarResolutionRestrict P).mapHomologyIsoLeftDerivedObj
        (tensorBarComplexIso P) n).hom ≫
      ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).map
        (extensionModuleRestrictIso P).hom :=
  rfl

end DCAG.CompleteIntersection
