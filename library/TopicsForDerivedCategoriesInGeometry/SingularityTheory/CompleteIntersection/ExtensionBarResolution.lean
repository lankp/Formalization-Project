/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.Pushout
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChange

/-!
# The bar resolution of the quotient of an extension

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R` with `A = P.Ring` projective over `k`.  Tensoring the
two-sided bar resolution of `A` over its right `A`-action with `R` gives a resolution of `R` by
projective modules over `A ⊗[k] R`, that is, by projective left `A`-modules with a compatible
right `R`-action ([Lan26l, Remark 4.3]).

## Main definitions

* `DCAG.CompleteIntersection.extensionTensorRight`,
  `DCAG.CompleteIntersection.extensionTensorLeft`: the homomorphisms
  `A ⊗[k] A → A ⊗[k] R → R ⊗[k] R`.
* `DCAG.CompleteIntersection.extensionModule`: `R` as a module over `A ⊗[k] R`.
* `DCAG.CompleteIntersection.extensionBarResolution`: the resolution.

## Main results

* `DCAG.CompleteIntersection.free_extensionBarResolution_X`: the terms of the resolution are
  free over `A`.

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

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The homomorphism `A ⊗[k] A → A ⊗[k] R` induced on the second factor by an extension
`A → R` of `k`-algebras. -/
def extensionTensorRight : P.Ring ⊗[k] P.Ring →+* P.Ring ⊗[k] R :=
  (Algebra.TensorProduct.map (AlgHom.id k P.Ring) (IsScalarTower.toAlgHom k P.Ring R)).toRingHom

/-- The homomorphism `A ⊗[k] R → R ⊗[k] R` induced on the first factor by an extension `A → R`
of `k`-algebras. -/
def extensionTensorLeft : P.Ring ⊗[k] R →+* R ⊗[k] R :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P.Ring R) (AlgHom.id k R)).toRingHom

/-- For a presentation `A → R` of `k`-algebras, the homomorphism `A ⊗[k] A → A ⊗[k] R` sends `a ⊗ b`
to the tensor product of `a` and the image of `b`. -/
@[simp]
lemma extensionTensorRight_tmul (a b : P.Ring) :
    extensionTensorRight P (a ⊗ₜ[k] b) = a ⊗ₜ[k] algebraMap P.Ring R b :=
  rfl

/-- For a presentation `A → R` of `k`-algebras, the homomorphism `A ⊗[k] R → R ⊗[k] R` sends `a ⊗ r`
to the tensor product of the image of `a` and `r`. -/
@[simp]
lemma extensionTensorLeft_tmul (a : P.Ring) (r : R) :
    extensionTensorLeft P (a ⊗ₜ[k] r) = algebraMap P.Ring R a ⊗ₜ[k] r :=
  rfl

/-- The square of `A → A ⊗[k] R` and `R → R ⊗[k] R` is a pushout square. -/
lemma isPushout_extensionTensorLeft :
    IsPushout
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R))
      (CommRingCat.ofHom (algebraMap P.Ring R)) (CommRingCat.ofHom (extensionTensorLeft P))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)) :=
  CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R)

/-- For a presentation `A → R` of `k`-algebras, the composite `A ⊗[k] A → A ⊗[k] R → R ⊗[k] R` is
the tensor square of `A → R`. -/
lemma extensionTensorLeft_comp_extensionTensorRight :
    (extensionTensorLeft P).comp (extensionTensorRight P) = extensionTensorMap P := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- For a presentation `A → R` of `k`-algebras, the homomorphism `A ⊗[k] A → A ⊗[k] R` is
surjective. -/
lemma extensionTensorRight_surjective : Function.Surjective (extensionTensorRight P) :=
  TensorProduct.map_surjective Function.surjective_id P.algebraMap_surjective

/-- For a presentation `A → R` of `k`-algebras, the homomorphism `A ⊗[k] A → A ⊗[k] R` is the base
change of `A → R` along the second inclusion `A → A ⊗[k] A`. -/
lemma isPushout_extensionTensorRight :
    IsPushout (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom)
      (CommRingCat.ofHom (algebraMap P.Ring R)) (CommRingCat.ofHom (extensionTensorRight P))
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom) :=
  CommRingCat.isPushout_includeRight_map k P.Ring (IsScalarTower.toAlgHom k P.Ring R)

/-- The ring `R` as a module over `A ⊗[k] R`, for an extension `A → R`: `A` acts through
`A → R` and `R` by multiplication. -/
def extensionModule : ModuleCat.{u} (P.Ring ⊗[k] R) :=
  (restrictScalars.{u, u, u} (extensionTensorLeft P)).obj (diagonalModule k R)

/-- The homomorphism `A → R` of an extension, as a morphism of `A ⊗[k] A`-modules from the
diagonal bimodule `A` to `R`. -/
def diagonalModuleToExtensionModule :
    diagonalModule k P.Ring ⟶
      (restrictScalars.{u, u, u} (extensionTensorRight P)).obj (extensionModule P) :=
  diagonalModuleMap (IsScalarTower.toAlgHom k P.Ring R) ≫
    (restrictScalarsComp'App (extensionTensorRight P) (extensionTensorLeft P)
      (extensionTensorMap P) (extensionTensorLeft_comp_extensionTensorRight P).symm
      (diagonalModule k R)).hom

/-- The morphism `(A ⊗[k] R) ⊗[A ⊗[k] A] A ⟶ R` of `A ⊗[k] R`-modules, `x ⊗ a ↦ x • a`; it is an
isomorphism. -/
def extendScalarsDiagonalModuleToExtensionModule :
    (extendScalars.{u, u, u} (extensionTensorRight P)).obj (diagonalModule k P.Ring) ⟶
      extensionModule P :=
  ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorRight P)).homEquiv _ _).symm
    (diagonalModuleToExtensionModule P)

/-- The morphism `(A ⊗[k] R) ⊗[A ⊗[k] A] A ⟶ R` is an isomorphism. -/
instance instIsIsoExtendScalarsDiagonalModuleToExtensionModule :
    IsIso (extendScalarsDiagonalModuleToExtensionModule P) := by
  refine ExtendScalars.isIso_homEquiv_symm_of_surjective _ (extensionTensorRight_surjective P)
    (diagonalModuleToExtensionModule P) (fun m ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨a, ha⟩ := P.algebraMap_surjective (diagonalModuleEquiv k R m)
    exact ⟨(diagonalModuleEquiv k P.Ring).symm a,
      (diagonalModuleEquiv k R).symm_apply_eq.2 ha⟩
  · have h : algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a) = 0 :=
      (diagonalModuleEquiv k R).symm.injective (ha.trans (map_zero _).symm)
    refine ⟨1 ⊗ₜ[k] diagonalModuleEquiv k P.Ring a, (diagonalModuleEquiv k P.Ring).symm 1, ?_, ?_⟩
    · rw [extensionTensorRight_tmul, h, TensorProduct.tmul_zero]
    · apply (diagonalModuleEquiv k P.Ring).injective
      simp

/-- The two-sided bar resolution of `A` tensored over its right `A`-action with `R`: a
resolution of `R` by projective `A ⊗[k] R`-modules, with `(A ⊗[k] R) ⊗[A ⊗[k] A] Bₙ` in degree `n`
for the terms `Bₙ` of the bar resolution, which is
$A \otimes_k A^{\otimes_k n} \otimes_k R$ (`extensionBarResolutionXIso`). -/
def extensionBarResolution [Module.Projective k P.Ring] :
    ProjectiveResolution (extensionModule P) where
  complex := ((extendScalars.{u, u, u} (extensionTensorRight P)).mapHomologicalComplex _).obj
    (diagonalBarResolution k P.Ring).complex
  projective n := inferInstanceAs (Projective ((extendScalars.{u, u, u}
    (extensionTensorRight P)).obj ((diagonalBarResolution k P.Ring).complex.X n)))
  π := ((extendScalars.{u, u, u} (extensionTensorRight P)).mapHomologicalComplex _).map
      (diagonalBarResolution k P.Ring).π ≫
    (HomologicalComplex.singleMapHomologicalComplex
      (extendScalars.{u, u, u} (extensionTensorRight P)) (ComplexShape.down ℕ) 0).hom.app _ ≫
    (ChainComplex.single₀ _).map (extendScalarsDiagonalModuleToExtensionModule P)
  quasiIso := by
    have := quasiIso_extendScalars_map_barResolutionAugmentation
      (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom
      (algebraMap P.Ring R) (extensionTensorRight P)
      (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom
      (isPushout_extensionTensorRight P)
      (diagonalModule k P.Ring)
    exact (quasiIso_iff_comp_right _ _).2 this

/-- **Remark 4.3** (`rmk:bar_notation`), the terms of the resolution of `R` are free over `A`: they
are free over `A ⊗[k] R`, which is free over `A`, if `A` and `R` are free over `k`, for example if
`k` is a field.

Source statement: "The resulting complex is a resolution of $R$ by free left $A$-modules with a
compatible right $R$-action". -/
@[paper Lan26l "rmk:bar_notation" "(freeness of the resolution of R)"]
theorem free_extensionBarResolution_X [Module.Free k P.Ring] [Module.Free k R] (n : ℕ) :
    Module.Free P.Ring ((restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).obj
        ((extensionBarResolution P).complex.X n)) :=
  have := free_diagonalBarResolution_X k P.Ring n
  have : Module.Free (P.Ring ⊗[k] R) ((extensionBarResolution P).complex.X n) :=
    free_extendScalars (extensionTensorRight P) ((diagonalBarResolution k P.Ring).complex.X n)
  let e : P.Ring ⊗[k] R ≃ₗ[P.Ring] (restrictScalars.{u, u, u}
      (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).obj
        (ModuleCat.of (P.Ring ⊗[k] R) (P.Ring ⊗[k] R)) :=
    { AddEquiv.refl (P.Ring ⊗[k] R) with map_smul' := fun a x ↦ Algebra.smul_def a x }
  have := Module.Free.of_equiv e
  free_restrictScalars _ _

end DCAG.CompleteIntersection
