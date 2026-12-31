/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/CochainBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.Linear
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Base change of Hom complexes

Let `f : A → B` be a homomorphism of commutative rings and `P` and `F` complexes of `A`-modules.
Extension of scalars gives a morphism from the base change of the Hom complex of `P` and `F` to the
Hom complex of the base changes. It is an isomorphism if the terms of `P` are finite free and `F` is
bounded.

## Main definitions

* `DCAG.RelativelyPerfect.homCochainRestrict`: the cochains from `P` to a bounded complex as a
  finite product.
* `DCAG.RelativelyPerfect.homCochainExtendScalars`: the extension of scalars of a cochain.
* `DCAG.RelativelyPerfect.homCochainBaseChange` and `DCAG.RelativelyPerfect.homComplexBaseChange`:
  the base change map on cochains, and on Hom complexes.

## Main results

* `DCAG.RelativelyPerfect.linearMap_isBaseChange_of_finiteFree`: the statement for a finite free
  module.
* `DCAG.RelativelyPerfect.homCochainBaseChange_bijective`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped TensorProduct

namespace DCAG.RelativelyPerfect

universe u v w

/-- A cochain from `P` to a complex `F` in the degrees `a, …, b` is the family of its components in
these degrees. -/
def homCochainRestrict
    {A : Type u} [CommRing A] (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    (n a b : ℤ) [F.IsStrictlyGE a] [F.IsStrictlyLE b] :
    CochainComplex.HomComplex.Cochain P F n ≃ₗ[A]
      (t : {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}) →
        (P.X t.val.p ⟶ F.X t.val.q) := by
  classical
  refine
    { toFun := fun z t ↦ z t.val
      invFun := fun z t ↦ if h : a ≤ t.q ∧ t.q ≤ b then z ⟨t, h⟩ else 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    funext t
    dsimp
    split_ifs with h
    · rfl
    · by_cases ha : t.q < a
      · exact (F.isZero_of_isStrictlyGE a t.q ha).eq_of_tgt _ _
      · exact (F.isZero_of_isStrictlyLE b t.q (by lia)).eq_of_tgt _ _
  · intro z
    funext t
    exact dite_eq_left t.property

/-- A cochain of degree `n` has finitely many components with target in the degrees `a, …, b`. -/
lemma finite_homCochain_support (n a b : ℤ) :
    Finite {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b} := by
  apply Finite.of_injective
    (fun t ↦ (⟨t.val.q, t.property⟩ : Set.Icc a b))
  intro ⟨⟨p, q, hpq⟩, h⟩ ⟨⟨p', q', hpq'⟩, h'⟩ he
  have hq : q = q' := congrArg Subtype.val he
  have hp : p = p' := by lia
  subst p'
  subst q'
  rfl

open scoped ModuleCat.Algebra

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower

/-- The extension of scalars of a cochain. -/
def homCochainExtendScalars
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (n : ℤ) :
    let := f.toAlgebra
    CochainComplex.HomComplex.Cochain P F n →ₗ[A]
      CochainComplex.HomComplex.Cochain
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj F) n := by
  let := f.toAlgebra
  refine
    { toFun := fun z ↦ z.map (ModuleCat.extendScalars f)
      map_add' := fun z w ↦ CochainComplex.HomComplex.Cochain.map_add z w _
      map_smul' := fun a z ↦ CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq ↦
        ModuleCat.hom_ext (LinearMap.baseChange_smul a (z.v p q hpq).hom) }

/-- The linear map from the base change of the cochains to the cochains of the base changes. -/
def homCochainBaseChange
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (n : ℤ) :
    ((ModuleCat.extendScalars.{u, v, w} f).obj
      ((CochainComplex.HomComplexR A P F).X n)) →ₗ[B]
      CochainComplex.HomComplex.Cochain
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj F) n := by
  let := f.toAlgebra
  exact LinearMap.liftBaseChange B (homCochainExtendScalars f P F n)

/-- The base change map on cochains commutes with the differential. -/
lemma δ_comp_liftBaseChange {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (i j : ℤ) :
    let := f.toAlgebra
    (CochainComplex.HomComplex.δ_hom B _ _ i j).comp
        (LinearMap.liftBaseChange B (homCochainExtendScalars f P F i)) =
      (LinearMap.liftBaseChange B (homCochainExtendScalars f P F j)).comp
        ((CochainComplex.HomComplex.δ_hom A P F i j).baseChange B) := by
  let := f.toAlgebra
  refine TensorProduct.AlgebraTensorModule.ext fun a z ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    map_smul]
  exact congrArg (a • ·)
    (CochainComplex.HomComplex.δ_map i j z (ModuleCat.extendScalars f))

/-- The morphism from the base change of the Hom complex to the Hom complex of the base changes. -/
def homComplexBaseChange
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) :
    ((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.HomComplexR A P F) ⟶
      CochainComplex.HomComplexR B
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj F) where
  f n := by
    let := f.toAlgebra
    exact ModuleCat.ofHom (X := B ⊗[A] CochainComplex.HomComplex.Cochain P F n)
      (homCochainBaseChange f P F n)
  comm' i j _ := by
    let := f.toAlgebra
    refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
    change B ⊗[A] CochainComplex.HomComplex.Cochain P F i at t
    change (CochainComplex.HomComplex.δ_hom B _ _ i j) (homCochainBaseChange f P F i t) =
      homCochainBaseChange f P F j
        ((LinearMap.baseChange B (CochainComplex.HomComplex.δ_hom A P F i j)) t)
    exact LinearMap.congr_fun (δ_comp_liftBaseChange f P F i j) t

/-- For a finite free module `M` the linear maps between the base changes of `M` and `N` are the
base change of those between `M` and `N`. -/
lemma linearMap_isBaseChange_of_finiteFree
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    [Module.Finite A M] [Module.Free A M] :
    IsBaseChange B (LinearMap.baseChangeHom A B M N) := by
  have h := (TensorProduct.isBaseChange (R := A) (M := M) B).linearMapLeftRight
    (TensorProduct.isBaseChange (R := A) (M := N) B)
  convert h using 1
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul b x =>
    calc
      b ⊗ₜ[A] z x = b • (1 ⊗ₜ[A] z x) := by simp [TensorProduct.smul_tmul']
      _ = b • _ := congrArg (b • ·) (IsBaseChange.linearMapLeftRightHom_comp_apply
          (TensorProduct.isBaseChange (R := A) (M := M) B) (TensorProduct.mk A B N 1) z x).symm
      _ = _ := by rw [← map_smul]; congr 1; simp [TensorProduct.smul_tmul']

/-- If the terms of `P` are finite free and `F` is bounded, the base change map on cochains is
bijective. -/
lemma homCochainBaseChange_bijective
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (a b n : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)] :
    Function.Bijective (homCochainBaseChange f P F n) := by
  let := f.toAlgebra
  let I := {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}
  have : Finite I := finite_homCochain_support n a b
  let Ext := (ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)
  let P' := Ext.obj P
  let F' := Ext.obj F
  let eM := (homCochainRestrict P F n a b).trans
    (LinearEquiv.piCongrRight fun t : I ↦
      (ModuleCat.homLinearEquiv (S := A) (M := P.X t.val.p) (N := F.X t.val.q)))
  let eN := (homCochainRestrict P' F' n a b).trans
    (LinearEquiv.piCongrRight fun t : I ↦
      (ModuleCat.homLinearEquiv (S := B) (M := P'.X t.val.p) (N := F'.X t.val.q)))
  dsimp [P', F', Ext] at eN
  let : IsScalarTower A B ((t : I) →
      B ⊗[A] (P.X t.val.p) →ₗ[B] B ⊗[A] (F.X t.val.q)) :=
    ⟨fun r s z ↦ by funext t; apply LinearMap.ext; intro x; exact smul_assoc r s (z t x)⟩
  let g := LinearMap.pi fun t : I ↦
    (LinearMap.baseChangeHom A B (P.X t.val.p) (F.X t.val.q)).comp (LinearMap.proj t)
  have hg : IsBaseChange B g :=
    IsBaseChange.pi _ (fun t ↦ linearMap_isBaseChange_of_finiteFree _ _)
  let e := (eM.baseChange A B).trans (hg.equiv.trans eN.symm)
  have he : LinearMap.liftBaseChange B (homCochainExtendScalars f P F n) = e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun c z ↦ eN.injective ?_
    simp only [LinearMap.liftBaseChange_tmul, map_smul, e, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
    exact (eN.apply_symm_apply (hg.equiv (c ⊗ₜ[A] eM z))).symm
  change Function.Bijective (LinearMap.liftBaseChange B (homCochainExtendScalars f P F n))
  rw [he]
  exact e.bijective

end DCAG.RelativelyPerfect
