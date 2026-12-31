/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/ExtendScalarsCentral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Natural endomorphisms of extension of scalars

Let `f : A →+* B` be a homomorphism of commutative rings. A natural endomorphism of the functor `M ↦
B ⊗_A M`, on a full subcategory of `A`-modules that contains `A`, is multiplication by an element of
`B`.

## Main results

* `ModuleCat.ExtendScalars.natTrans_app_eq_smul`: this statement.
* `ModuleCat.ExtendScalars.natTrans_app_comp_eq`: such an endomorphism commutes with every
  `B`-linear map between modules `B ⊗_A M`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleCat.ExtendScalars

open scoped ChangeOfRings

variable {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B}
  {P : ObjectProperty (ModuleCat.{u} A)}

/-- The `A`-linear map `A ⟶ M`, `a ↦ a • m`. -/
private def toSpanSingleton (M : ModuleCat.{u} A) (m : M) : ModuleCat.of A A ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton A M m)

/-- We have `a • (1 ⊗ 1) = a ⊗ 1` in `B ⊗_A A`. -/
private theorem smul_one_tmul_one (a : B) :
    a • (show (ModuleCat.extendScalars f).obj (ModuleCat.of A A) from (1 : B) ⊗ₜ[A,f] (1 : A)) =
      a ⊗ₜ[A,f] (1 : A) := by
  exact (ExtendScalars.smul_tmul (f := f) (M := ModuleCat.of A A) a 1 (1 : A)).trans
    (by rw [mul_one])

/-- The extension of `a ↦ a • m` sends `1 ⊗ 1` to `1 ⊗ m`. -/
private theorem map_toSpanSingleton_one_tmul_one (M : ModuleCat.{u} A) (m : M) :
    (ModuleCat.extendScalars f).map (toSpanSingleton M m) ((1 : B) ⊗ₜ[A,f] (1 : A)) =
      (1 : B) ⊗ₜ[A,f] m := by
  change (1 : B) ⊗ₜ[A,f] ((1 : A) • m) = _
  rw [one_smul]

/-- The value of `δ_M` at `1 ⊗ m` is the image of `δ_A(1 ⊗ 1)` under the extension of `a ↦ a • m`.
-/
private theorem natTrans_app_tmul (hA : P (ModuleCat.of A A))
    (δ : P.ι ⋙ ModuleCat.extendScalars f ⟶ P.ι ⋙ ModuleCat.extendScalars f)
    (M : P.FullSubcategory) (m : M.obj) :
    δ.app M ((1 : B) ⊗ₜ[A,f] m) =
      (ModuleCat.extendScalars f).map (toSpanSingleton M.obj m)
        (δ.app ⟨ModuleCat.of A A, hA⟩ ((1 : B) ⊗ₜ[A,f] (1 : A))) := by
  have h := congrArg (fun g => g.hom ((1 : B) ⊗ₜ[A,f] (1 : A)))
    (δ.naturality (X := ⟨ModuleCat.of A A, hA⟩) (Y := M)
      (ObjectProperty.homMk (toSpanSingleton M.obj m)))
  exact (congrArg (δ.app M) (map_toSpanSingleton_one_tmul_one (f := f) M.obj m).symm).trans h

/-- A natural endomorphism of extension of scalars is multiplication by an element of `B`. -/
theorem natTrans_app_eq_smul (hA : P (ModuleCat.of A A))
    (δ : P.ι ⋙ ModuleCat.extendScalars f ⟶ P.ι ⋙ ModuleCat.extendScalars f) :
    ∃ u : B, ∀ M : P.FullSubcategory,
      δ.app M = u • 𝟙 ((ModuleCat.extendScalars f).obj M.obj) := by
  let u : B := TensorProduct.rid A ((restrictScalars f).obj (of B B))
    (δ.app ⟨ModuleCat.of A A, hA⟩ ((1 : B) ⊗ₜ[A,f] (1 : A)))
  let e₁ : (ModuleCat.extendScalars f).obj (ModuleCat.of A A) := (1 : B) ⊗ₜ[A,f] (1 : A)
  have hu : δ.app ⟨ModuleCat.of A A, hA⟩ e₁ = u • e₁ := by
    rw [smul_one_tmul_one]
    exact ((TensorProduct.rid A ((restrictScalars f).obj (of B B))).symm_apply_apply _).symm
  refine ⟨u, fun M => ExtendScalars.hom_ext fun m => ?_⟩
  have h1 := map_toSpanSingleton_one_tmul_one (f := f) M.obj m
  calc δ.app M ((1 : B) ⊗ₜ[A,f] m)
      = (ModuleCat.extendScalars f).map (toSpanSingleton M.obj m)
          (δ.app ⟨ModuleCat.of A A, hA⟩ e₁) := natTrans_app_tmul hA δ M m
    _ = (ModuleCat.extendScalars f).map (toSpanSingleton M.obj m) (u • e₁) := by rw [hu]
    _ = (u • 𝟙 ((ModuleCat.extendScalars f).obj M.obj))
          ((ModuleCat.extendScalars f).map (toSpanSingleton M.obj m) e₁) := map_smul _ _ _
    _ = (u • 𝟙 ((ModuleCat.extendScalars f).obj M.obj)) ((1 : B) ⊗ₜ[A,f] m) :=
          congrArg (u • 𝟙 ((ModuleCat.extendScalars f).obj M.obj)) h1

/-- A natural endomorphism of extension of scalars commutes with every `B`-linear map between its
values. -/
theorem natTrans_app_comp_eq (hA : P (ModuleCat.of A A))
    (δ : P.ι ⋙ ModuleCat.extendScalars f ⟶ P.ι ⋙ ModuleCat.extendScalars f)
    {M N : P.FullSubcategory}
    (φ : (ModuleCat.extendScalars f).obj M.obj ⟶ (ModuleCat.extendScalars f).obj N.obj) :
    δ.app M ≫ φ = φ ≫ δ.app N := by
  obtain ⟨u, hu⟩ := natTrans_app_eq_smul hA δ
  rw [hu, hu]
  exact (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg (u • ·)
    ((Category.id_comp φ).trans (Category.comp_id φ).symm)).trans
      (Linear.comp_smul _ _ _ _ _ _).symm)

/-- An element of `B` that acts as the identity on `B ⊗_A A` is `1`. -/
theorem eq_one_of_smul_id_eq_id (a : B)
    (h : a • 𝟙 ((ModuleCat.extendScalars f).obj (ModuleCat.of A A)) = 𝟙 _) : a = 1 := by
  let e₁ : (ModuleCat.extendScalars f).obj (ModuleCat.of A A) := (1 : B) ⊗ₜ[A,f] (1 : A)
  have h₁ : a • e₁ = e₁ := congrArg (fun g => g.hom e₁) h
  rw [smul_one_tmul_one] at h₁
  exact (TensorProduct.rid A ((restrictScalars f).obj (of B B))).symm.injective h₁

end ModuleCat.ExtendScalars

end
