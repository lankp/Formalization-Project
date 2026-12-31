/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensor

/-!
# Morphisms out of a tensor product along a pushout of rings

For a pushout square of commutative rings with sides `f : A → B`, `a : A → C`, `g : C → D`,
`b : B → D`, a morphism `(D ⊗_C Y) ⊗_R M ⟶ N` of complexes of `B`-modules corresponds, by
associativity and the adjunction between extension and restriction of scalars along `f`, to a
morphism `Y ⊗_R M ⟶ N` of complexes of `A`-modules.  This file gives a criterion for the latter to
be an isomorphism when `Y` is a module in degree zero.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorTranspose`: the morphism `Y ⊗_R M ⟶ N`.

## Main results

* `CochainComplex.ExtendScalars.isIso_restrictTensorTranspose_single`: the criterion.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

variable {A B C D R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing R]
  {f : A →+* B} {a : A →+* C} {g : C →+* D} {b : B →+* D} {j : R →+* C} {i : R →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (CommRingCat.ofHom b)) (h : g.comp j = i)

section

variable {Y : CochainComplex (ModuleCat.{u} C) ℤ} {M : CochainComplex (ModuleCat.{u} R) ℤ}
  {N : CochainComplex (ModuleCat.{u} B) ℤ}

/-- The morphism `Y ⊗_R M ⟶ N` of complexes of `A`-modules corresponding to a morphism
`(D ⊗_C Y) ⊗_R M ⟶ N` of complexes of `B`-modules. -/
def restrictTensorTranspose (v : restrictTensor b i ((mapCochainComplex g).obj Y) M ⟶ N) :
    restrictTensor a j Y M ⟶
      ((restrictScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj N :=
  ((extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).homEquiv _ _
    ((extendRestrictTensorIso hsq h Y M).hom ≫ v)

/-- The morphism `B ⊗_A (Y ⊗_R M) ⟶ N` corresponding under adjunction to `Y ⊗_R M ⟶ N` is the
associativity isomorphism `B ⊗_A (Y ⊗_R M) ≅ (D ⊗_C Y) ⊗_R M` followed by the given morphism `v`. -/
lemma homEquiv_symm_restrictTensorTranspose
    (v : restrictTensor b i ((mapCochainComplex g).obj Y) M ⟶ N) :
    (((extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).homEquiv _ _).symm (restrictTensorTranspose hsq h v) =
      (extendRestrictTensorIso hsq h Y M).hom ≫ v :=
  Equiv.symm_apply_apply _ _

/-- The correspondence between morphisms `(D ⊗_C Y) ⊗_R M ⟶ N` and `Y ⊗_R M ⟶ N` is natural in the
complex `Y`. -/
lemma restrictTensorMap_comp_restrictTensorTranspose
    {Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y' ⟶ Y)
    (v : restrictTensor b i ((mapCochainComplex g).obj Y) M ⟶ N) :
    restrictTensorMap a j y M ≫ restrictTensorTranspose hsq h v =
      restrictTensorTranspose hsq h (restrictTensorMap b i ((mapCochainComplex g).map y) M ≫ v) :=
  (Adjunction.homEquiv_naturality_left _ _ _).symm.trans (congrArg _
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
      (extendRestrictTensorIso_hom_naturality hsq h y M)).trans (Category.assoc _ _ _))))

/-- The morphism `Y ⊗_R M ⟶ N` corresponding to `v : (D ⊗_C Y) ⊗_R M ⟶ N` sends `y ⊗ m` to
`v((1 ⊗ y) ⊗ m)`. -/
lemma restrictTensorTranspose_f_mk
    (v : restrictTensor b i ((mapCochainComplex g).obj Y) M ⟶ N) (p q n : ℤ) (hn : p + q = n)
    (y : Y.X p) (m : M.X q) :
    (restrictTensorTranspose hsq h v).f n (restrictTensorMk a j Y M p q n hn y m) =
      v.f n (restrictTensorMk b i ((mapCochainComplex g).obj Y) M p q n hn
        (ExtendScalars.mk g 1 y) m) := by
  have h₁ := HomologicalComplex.congr_hom (Adjunction.homEquiv_unit
    ((extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)) _ _
      ((extendRestrictTensorIso hsq h Y M).hom ≫ v)) n
  exact (congrArg (fun r ↦ r (restrictTensorMk a j Y M p q n hn y m)) h₁).trans
    (congrArg (v.f n) (extendRestrictTensorIso_hom_f_mk hsq h Y M p q n hn y m))

end

/-! ### A module in degree zero -/

variable {ρ : ModuleCat.{u} C} {M : CochainComplex (ModuleCat.{u} R) ℤ}
  {N : CochainComplex (ModuleCat.{u} B) ℤ}

/-- An element of a module as an element of degree zero of the complex concentrated there. -/
def singleMk (e : ρ) : ((HomologicalComplex.single (ModuleCat.{u} C) (ComplexShape.up ℤ) 0).obj
    ρ).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ρ).inv e

/-- `singleMk e` is the image of `e` under the inverse of the isomorphism of the term in degree `0`
with `ρ`. -/
lemma singleMk_eq (e : ρ) :
    singleMk e = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ρ).inv e :=
  rfl

private lemma exists_tmul_mk_one_eq {N : ModuleCat.{u} R} (e : ρ)
    (he : ∀ x : ρ, ∃ r : R, x = j r • e) (z : (ρ ⊗ (extendScalars j).obj N : ModuleCat.{u} C)) :
    ∃ m : N, e ⊗ₜ[C] ExtendScalars.mk j 1 m = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', by rw [map_add, TensorProduct.tmul_add]⟩
  | tmul x l =>
    induction l using ExtendScalars.induction_on with
    | add l l' hl hl' =>
      obtain ⟨m, hm⟩ := hl
      obtain ⟨m', hm'⟩ := hl'
      exact ⟨m + m', by rw [map_add, TensorProduct.tmul_add, hm, hm', TensorProduct.tmul_add]⟩
    | mk c m =>
      obtain ⟨r, hr⟩ := he (c • x)
      refine ⟨r • m, ?_⟩
      have h₁ : ExtendScalars.mk j c m = c • ExtendScalars.mk j 1 m := by
        rw [ExtendScalars.smul_mk, mul_one]
      have h₂ : ExtendScalars.mk j 1 (r • m) = j r • ExtendScalars.mk j 1 m := by
        rw [ExtendScalars.smul_mk, mul_one, ← ExtendScalars.mk_mul_map, one_mul]
      rw [h₁, h₂]
      exact (TensorProduct.smul_tmul _ _ _).symm.trans
        ((congrArg (· ⊗ₜ[C] ExtendScalars.mk j 1 m) hr.symm).trans
          (TensorProduct.smul_tmul _ _ _))

variable (a j) in
/-- If the `C`-module `ρ` is `R • e`, every element of `ρ ⊗_R M` is of the form `e ⊗ m`. -/
lemma restrictTensorMk_single_surjective (e : ρ) (he : ∀ x : ρ, ∃ r : R, x = j r • e) (n : ℤ) :
    Function.Surjective (restrictTensorMk a j
      ((HomologicalComplex.single (ModuleCat.{u} C) (ComplexShape.up ℤ) 0).obj ρ) M 0 n n
        (zero_add n) (singleMk e)) := by
  intro t
  let L := (mapCochainComplex j).obj M
  let E := TotalTensorComplex.SingleTensor.singleTensorTermIso ρ L n
  obtain ⟨m, hm⟩ := exists_tmul_mk_one_eq (N := M.X n) e he (E.hom t)
  refine ⟨m, ?_⟩
  have h₁ := congrArg (fun q ↦ q (e ⊗ₜ[C] ExtendScalars.mk j 1 m))
    (TotalTensorComplex.SingleTensor.singleTensorTermIso_inv ρ L n)
  exact h₁.symm.trans ((congrArg E.inv hm).trans (congrArg (fun q ↦ q t) E.hom_inv_id))

/-- If the `C`-module `ρ` is `R • e` and a morphism `v : (D ⊗_C ρ) ⊗_R M ⟶ N` induces a bijection
`m ↦ v ((1 ⊗ e) ⊗ m)` in every degree, then the corresponding morphism `ρ ⊗_R M ⟶ N` is an
isomorphism of complexes of `A`-modules. -/
theorem isIso_restrictTensorTranspose_single (e : ρ) (he : ∀ x : ρ, ∃ r : R, x = j r • e)
    (v : restrictTensor b i ((mapCochainComplex g).obj
      ((HomologicalComplex.single (ModuleCat.{u} C) (ComplexShape.up ℤ) 0).obj ρ)) M ⟶ N)
    (hv : ∀ n : ℤ, Function.Bijective fun m : M.X n ↦ v.f n
      (restrictTensorMk b i _ M 0 n n (zero_add n) (ExtendScalars.mk g 1 (singleMk e)) m)) :
    IsIso (restrictTensorTranspose hsq h v) := by
  have : ∀ n, IsIso ((restrictTensorTranspose hsq h v).f n) := by
    intro n
    have hs := restrictTensorMk_single_surjective a j (M := M) e he n
    have hc : (fun t ↦ (restrictTensorTranspose hsq h v).f n t) ∘ restrictTensorMk a j _ M 0 n n
        (zero_add n) (singleMk e) = fun m ↦ v.f n (restrictTensorMk b i _ M 0 n n (zero_add n)
          (ExtendScalars.mk g 1 (singleMk e)) m) :=
      funext fun m ↦ restrictTensorTranspose_f_mk hsq h v 0 n n (zero_add n) (singleMk e) m
    have hv' := hv n
    rw [← hc] at hv'
    exact (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(hv'.1.of_comp_right hs), hv'.2.of_comp⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end CochainComplex.ExtendScalars
