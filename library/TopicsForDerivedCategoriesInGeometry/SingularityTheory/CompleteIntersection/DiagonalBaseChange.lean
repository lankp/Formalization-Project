/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBarResolution
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChange.Defs

/-!
# The base change of the diagonal bimodule along a surjection

Let `k` be a commutative ring, `R` a commutative `k`-algebra and `A → R` a surjection of
`k`-algebras, given as an extension `P : Algebra.Extension k R` with `A = P.Ring`.  This file
identifies the object
$$\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$$
of `D(R ⊗[k] R)` of [Lan26l, Remark 4.3], where `A` is the diagonal bimodule, when `A` is
projective over `k`, with the two-sided bar resolution of `A` tensored with `R ⊗[k] R` over
`A ⊗[k] A`.  The object is `diagonalBaseChange`, defined in
`SingularityTheory.CompleteIntersection.DiagonalBaseChange.Defs`.

## Main definitions

* `DCAG.CompleteIntersection.diagonalBaseChangeIsoBarComplex`: the isomorphism in
  `D(R ⊗[k] R)` of $\mathcal T_{R/A}$ with the two-sided bar resolution of `A` tensored with
  `R ⊗[k] R` over `A ⊗[k] A`.

## Main results

* `DCAG.CompleteIntersection.instIsLEDiagonalBaseChange`: $\mathcal T_{R/A}$ has no
  cohomology in positive degrees.
* `DCAG.CompleteIntersection.instIsIsoExtendScalarsDiagonalModuleHom`: multiplication
  induces an isomorphism `(R ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R`.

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

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- For a presentation `A → R` of `k`-algebras, the homomorphism `A ⊗[k] A → R ⊗[k] R` sends `a ⊗ b`
to the tensor product of the images of `a` and `b`. -/
@[simp]
lemma extensionTensorMap_tmul (a b : P.Ring) :
    extensionTensorMap P (a ⊗ₜ[k] b) = algebraMap P.Ring R a ⊗ₜ[k] algebraMap P.Ring R b :=
  rfl

/-! ### The module `(R ⊗[k] R) ⊗[A ⊗[k] A] A` -/

/-- The morphism `(R ⊗[k] R) ⊗[A ⊗[k] A] A ⟶ R` of `R ⊗[k] R`-modules, `x ⊗ a ↦ x • a`. -/
def extendScalarsDiagonalModuleHom :
    (ModuleCat.extendScalars.{u, u, u} (extensionTensorMap P)).obj (diagonalModule k P.Ring) ⟶
      diagonalModule k R :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).homEquiv _ _).symm
    (diagonalModuleMap (IsScalarTower.toAlgHom k P.Ring R))

/-- The homomorphism from the extension of scalars to `R ⊗[k] R` of the diagonal bimodule `A` to the
diagonal bimodule `R` sends `x ⊗ a` to `x` times the image of `a`. -/
lemma extendScalarsDiagonalModuleHom_mk (x : R ⊗[k] R) (a : diagonalModule k P.Ring) :
    extendScalarsDiagonalModuleHom P (ExtendScalars.mk (extensionTensorMap P) x a) =
      x • (diagonalModuleEquiv k R).symm
        (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a)) :=
  (ExtendScalars.homEquiv_symm_mk _ (diagonalModuleMap (IsScalarTower.toAlgHom k P.Ring R))
    x a).trans (congrArg (x • ·) (diagonalModuleMap_apply _ a))

/-- For a presentation `A → R` of `k`-algebras, the homomorphism `A ⊗[k] A → R ⊗[k] R` is
surjective. -/
lemma extensionTensorMap_surjective : Function.Surjective (extensionTensorMap P) :=
  TensorProduct.map_surjective P.algebraMap_surjective P.algebraMap_surjective

/-- Multiplication induces an isomorphism `(R ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R`. -/
instance instIsIsoExtendScalarsDiagonalModuleHom : IsIso (extendScalarsDiagonalModuleHom P) := by
  refine ExtendScalars.isIso_homEquiv_symm_of_surjective _ (extensionTensorMap_surjective P)
    (diagonalModuleMap (IsScalarTower.toAlgHom k P.Ring R)) (fun m ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨a, ha⟩ := P.algebraMap_surjective (diagonalModuleEquiv k R m)
    refine ⟨(diagonalModuleEquiv k P.Ring).symm a, (diagonalModuleMap_apply _ _).trans
      ((diagonalModuleEquiv k R).symm_apply_eq.2 ?_)⟩
    rwa [AddEquiv.apply_symm_apply]
  · have h : algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a) = 0 :=
      (diagonalModuleEquiv k R).symm.injective
        (((diagonalModuleMap_apply (IsScalarTower.toAlgHom k P.Ring R) a).symm.trans ha).trans
          (map_zero _).symm)
    refine ⟨diagonalModuleEquiv k P.Ring a ⊗ₜ[k] 1, (diagonalModuleEquiv k P.Ring).symm 1, ?_, ?_⟩
    · rw [extensionTensorMap_tmul, h, TensorProduct.zero_tmul]
    · apply (diagonalModuleEquiv k P.Ring).injective
      simp

/-! ### The object of the derived category -/

/-- The object $\mathcal T_{R/A}$ has no cohomology in positive degrees. -/
instance instIsLEDiagonalBaseChange : (diagonalBaseChange P).IsLE 0 :=
  have : (diagonal k P.Ring).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj (diagonalModule k P.Ring)).IsLE 0)
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).maps_t_le _ 0

variable [Module.Projective k P.Ring]

/-- **Remark 4.3** (`rmk:bar_notation`), the bar complex: the object $\mathcal T_{R/A}$ is computed
in `D(R ⊗[k] R)` by the two-sided bar resolution of `A` tensored with `R ⊗[k] R` over `A ⊗[k] A`.

Source statement: "Since $k$ is a field, the bar resolution has terms $A^{\otimes_k(n+2)}$ in
homological degree $n\geq0$, which are free $A\otimes_k A$-modules.  By tensoring this resolution
over $A\otimes_k A$ with $R\otimes_k R$, we obtain a complex whose term in homological degree $n$ is
$R\otimes_k A^{\otimes_k n}\otimes_k R$.  This complex computes $\mathcal{T}_{R/A}$ in $D(R\otimes_k
R)$, with the two $R$-actions on the outer factors."

Here `k` is a commutative ring over which `A` is projective, for example a field.  The terms of the
resolution are the iterated extensions of scalars `B₀ = (A ⊗[k] A) ⊗[A] A` and
`Bₙ₊₁ = (A ⊗[k] A) ⊗[A] Bₙ` along the second inclusion `A → A ⊗[k] A`, which are projective over
`A ⊗[k] A` (`diagonalBarResolution`); the identification of these terms and of their base changes
with the tensor powers of the source is `diagonalBarResolutionXIso` and
`extendDiagonalBarResolutionXIso`. -/
@[paper Lan26l "rmk:bar_notation" "(bar complex)"]
def diagonalBaseChangeIsoBarComplex :
    diagonalBaseChange P ≅ DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((diagonalBarResolution k P.Ring).complex.extend ComplexShape.embeddingDownNat)) :=
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).functor.mapIso
      (projectiveResolutionIsoSingle (diagonalBarResolution k P.Ring)).symm ≪≫
    derivedExtensionComparisonIso (extensionTensorMap P)
      ((diagonalBarResolution k P.Ring).complex.extend ComplexShape.embeddingDownNat)

end DCAG.CompleteIntersection
