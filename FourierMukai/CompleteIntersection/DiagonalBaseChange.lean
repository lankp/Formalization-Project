/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.DiagonalBarResolution
import FourierMukai.Tags.Attribute
import Mathlib.RingTheory.Extension.Basic
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTor

/-!
# The base change of the diagonal bimodule along a surjection

Let `k` be a commutative ring, `R` a commutative `k`-algebra and `A → R` a surjection of
`k`-algebras, given as an extension `P : Algebra.Extension k R` with `A = P.Ring`.  This file
defines the object
$$\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$$
of `D(R ⊗[k] R)` of [Lan26l, Remark 4.3], where `A` is the diagonal bimodule, and identifies it,
when `A` is projective over `k`, with the two-sided bar resolution of `A` tensored with
`R ⊗[k] R` over `A ⊗[k] A`.

## Main definitions

* `FourierMukai.CompleteIntersection.diagonalBaseChange`: the object $\mathcal T_{R/A}$.
* `FourierMukai.CompleteIntersection.diagonalBaseChangeIsoBarComplex`: the isomorphism in
  `D(R ⊗[k] R)` of $\mathcal T_{R/A}$ with the two-sided bar resolution of `A` tensored with
  `R ⊗[k] R` over `A ⊗[k] A`.

## Main results

* `FourierMukai.CompleteIntersection.instIsLEDiagonalBaseChange`: $\mathcal T_{R/A}$ has no
  cohomology in positive degrees.
* `FourierMukai.CompleteIntersection.diagonalBaseChangeHomologyZeroIso`:
  $H^0(\mathcal T_{R/A}) \cong R$, the diagonal bimodule.

## Implementation notes

The derived extension of scalars is AxiomMath's
`CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars` (Stacks 06Y5); that a
bounded above complex of projective modules computes it is its field
`comparison_isIso_of_projective`, used through
`RingTheory.TorIndependence.derivedExtensionComparisonIso` and
`RingTheory.TorIndependence.projectiveResolutionIsoSingle`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

open ModuleCat

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The homomorphism `A ⊗[k] A → R ⊗[k] R` induced by an extension `A → R` of `k`-algebras. -/
def extensionTensorMap : P.Ring ⊗[k] P.Ring →+* R ⊗[k] R :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P.Ring R)
    (IsScalarTower.toAlgHom k P.Ring R)).toRingHom

@[simp]
lemma extensionTensorMap_tmul (a b : P.Ring) :
    extensionTensorMap P (a ⊗ₜ[k] b) = algebraMap P.Ring R a ⊗ₜ[k] algebraMap P.Ring R b :=
  rfl

/-! ### The module `(R ⊗[k] R) ⊗[A ⊗[k] A] A` -/

lemma lmul'_extensionTensorMap (x : P.Ring ⊗[k] P.Ring) :
    Algebra.TensorProduct.lmul' k (S := R) (extensionTensorMap P x) =
      algebraMap P.Ring R (Algebra.TensorProduct.lmul' k (S := P.Ring) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

lemma diagonalModuleEquiv_symm_algebraMap_smul (x : P.Ring ⊗[k] P.Ring)
    (a : diagonalModule k P.Ring) :
    (diagonalModuleEquiv k R).symm (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring (x • a))) =
      extensionTensorMap P x • (diagonalModuleEquiv k R).symm
        (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a)) := by
  rw [diagonalModuleEquiv_smul, map_mul, ← lmul'_extensionTensorMap,
    diagonalModuleEquiv_symm_mul]

/-- The homomorphism `A → R` of an extension, as a morphism of `A ⊗[k] A`-modules from the
diagonal bimodule `A` to the diagonal bimodule `R`. -/
def diagonalModuleMap :
    diagonalModule k P.Ring ⟶
      (ModuleCat.restrictScalars.{u, u, u} (extensionTensorMap P)).obj (diagonalModule k R) :=
  ModuleCat.ofHom (X := diagonalModule k P.Ring)
    (Y := (ModuleCat.restrictScalars.{u, u, u} (extensionTensorMap P)).obj (diagonalModule k R))
    { toFun := fun a ↦ (diagonalModuleEquiv k R).symm
        (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a))
      map_add' := map_add (((diagonalModuleEquiv k R).symm.toAddMonoidHom.comp
        (algebraMap P.Ring R).toAddMonoidHom).comp (diagonalModuleEquiv k P.Ring).toAddMonoidHom)
      map_smul' := diagonalModuleEquiv_symm_algebraMap_smul P }

lemma diagonalModuleMap_apply (a : diagonalModule k P.Ring) :
    diagonalModuleMap P a = (diagonalModuleEquiv k R).symm
        (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a)) :=
  rfl

/-- The morphism `(R ⊗[k] R) ⊗[A ⊗[k] A] A ⟶ R` of `R ⊗[k] R`-modules, `x ⊗ a ↦ x • a`. -/
def extendScalarsDiagonalModuleHom :
    (ModuleCat.extendScalars.{u, u, u} (extensionTensorMap P)).obj (diagonalModule k P.Ring) ⟶
      diagonalModule k R :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).homEquiv _ _).symm
    (diagonalModuleMap P)

lemma extendScalarsDiagonalModuleHom_mk (x : R ⊗[k] R) (a : diagonalModule k P.Ring) :
    extendScalarsDiagonalModuleHom P (ExtendScalars.mk (extensionTensorMap P) x a) =
      x • (diagonalModuleEquiv k R).symm
        (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a)) :=
  ExtendScalars.homEquiv_symm_mk _ (diagonalModuleMap P) x a

lemma extensionTensorMap_surjective : Function.Surjective (extensionTensorMap P) :=
  TensorProduct.map_surjective P.algebraMap_surjective P.algebraMap_surjective

instance instIsIsoExtendScalarsDiagonalModuleHom : IsIso (extendScalarsDiagonalModuleHom P) := by
  refine ExtendScalars.isIso_homEquiv_symm_of_surjective _ (extensionTensorMap_surjective P)
    (diagonalModuleMap P) (fun m ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨a, ha⟩ := P.algebraMap_surjective (diagonalModuleEquiv k R m)
    exact ⟨(diagonalModuleEquiv k P.Ring).symm a,
      (diagonalModuleEquiv k R).symm_apply_eq.2 ha⟩
  · have h : algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a) = 0 :=
      (diagonalModuleEquiv k R).symm.injective (ha.trans (map_zero _).symm)
    refine ⟨diagonalModuleEquiv k P.Ring a ⊗ₜ[k] 1, (diagonalModuleEquiv k P.Ring).symm 1, ?_, ?_⟩
    · rw [extensionTensorMap_tmul, h, TensorProduct.zero_tmul]
    · apply (diagonalModuleEquiv k P.Ring).injective
      simp

/-! ### The object of the derived category -/

/-- The object $\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$ of
`D(R ⊗[k] R)`: the derived extension of scalars along `A ⊗[k] A → R ⊗[k] R` of the diagonal
bimodule `A`. -/
def diagonalBaseChange : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).functor.obj (diagonal k P.Ring)

/-- The object $\mathcal T_{R/A}$ has no cohomology in positive degrees. -/
instance instIsLEDiagonalBaseChange : (diagonalBaseChange P).IsLE 0 :=
  have : (diagonal k P.Ring).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj (diagonalModule k P.Ring)).IsLE 0)
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).maps_t_le _ 0

/-- **Remark 4.3** (`rmk:bar_notation`), degree zero: multiplication induces an isomorphism
$H^0(\mathcal T_{R/A}) \cong R$ of `R ⊗[k] R`-modules, where `R` is the diagonal bimodule.

Source statement: In degree zero, multiplication induces an isomorphism
$H^0(\mathcal{T}_{R/A}) \cong R\otimes_A R \cong R$ of $R\otimes_k R$-modules where $R$ has its
diagonal bimodule structure.

The isomorphism is the composite of AxiomMath's
`RingTheory.TorIndependence.derivedExtensionSingleIsoLeftDerived` in degree `0`, Mathlib's
`CategoryTheory.Functor.leftDerivedZeroIsoSelf` and the isomorphism
`(R ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R`, `x ⊗ a ↦ x • a`. -/
@[paper Lan26l "rmk:bar_notation" "(degree zero)"]
def diagonalBaseChangeHomologyZeroIso :
    (DerivedCategory.homologyFunctor _ 0).obj (diagonalBaseChange P) ≅ diagonalModule k R :=
  (derivedExtensionSingleIsoLeftDerived.{u, u + 1} (extensionTensorMap P) 0).app
      (diagonalModule k P.Ring) ≪≫
    (ModuleCat.extendScalars.{u, u, u} (extensionTensorMap P)).leftDerivedZeroIsoSelf.app
      (diagonalModule k P.Ring) ≪≫
    asIso (extendScalarsDiagonalModuleHom P)

variable [Module.Projective k P.Ring]

/-- The object $\mathcal T_{R/A}$ is computed by the two-sided bar resolution of `A` tensored
with `R ⊗[k] R` over `A ⊗[k] A`. -/
def diagonalBaseChangeIsoBarComplex :
    diagonalBaseChange P ≅ DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (diagonalBarResolution k P.Ring).cochainComplex) :=
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).functor.mapIso
      (projectiveResolutionIsoSingle (diagonalBarResolution k P.Ring)).symm ≪≫
    derivedExtensionComparisonIso (extensionTensorMap P)
      (diagonalBarResolution k P.Ring).cochainComplex

end FourierMukai.CompleteIntersection
