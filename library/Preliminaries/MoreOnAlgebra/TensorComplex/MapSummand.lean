/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.GradedObject.Monoidal

/-!
# Functors and the summands of a tensor product of graded objects

If a functor `F` preserves coproducts, then the images under `F` of the inclusions
`X₁^i ⊗ X₂^j ⟶ (X₁ ⊗ X₂)^n` with `i + j = n` form a coproduct.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.GradedObject.Monoidal

variable {I C D : Type*} [AddMonoid I] [Category* C] [MonoidalCategory C] [Category* D] (F : C ⥤ D)
  (X₁ X₂ : GradedObject I C) [HasTensor X₁ X₂] (n : I)
  [PreservesColimit (Discrete.functor ((((mapBifunctor (curriedTensor C) I I).obj X₁).obj
    X₂).mapObjFun (fun x ↦ x.1 + x.2) n)) F]

/-- The object `F ((X₁ ⊗ X₂)^n)` is the coproduct of the objects `F (X₁^i ⊗ X₂^j)` with
`i + j = n`. -/
noncomputable def isColimitMapCoconeTensorObj :
    IsColimit (F.mapCocone ((((mapBifunctor (curriedTensor C) I I).obj X₁).obj X₂).cofanMapObj
      (fun x ↦ x.1 + x.2) n)) :=
  isColimitOfPreserves F (isColimitCofanMapObj _ _ _)

variable {X₁ X₂ n}

/-- The map from `F ((X₁ ⊗ X₂)^n)` given by maps from the objects `F (X₁^i ⊗ X₂^j)`. -/
noncomputable def mapTensorObjDesc {A : D}
    (f : ∀ (i j : I) (_ : i + j = n), F.obj (X₁ i ⊗ X₂ j) ⟶ A) :
    F.obj (tensorObj X₁ X₂ n) ⟶ A :=
  (isColimitMapCoconeTensorObj F X₁ X₂ n).desc
    { pt := A, ι := Discrete.natTrans fun ⟨⟨(i, j), h⟩⟩ ↦ f i j h }

/-- `mapTensorObjDesc` on a summand. -/
@[reassoc (attr := simp)]
theorem map_ιTensorObj_mapTensorObjDesc {A : D}
    (f : ∀ (i j : I) (_ : i + j = n), F.obj (X₁ i ⊗ X₂ j) ⟶ A) (i j : I) (h : i + j = n) :
    F.map (ιTensorObj X₁ X₂ i j n h) ≫ mapTensorObjDesc F f = f i j h :=
  (isColimitMapCoconeTensorObj F X₁ X₂ n).fac _ ⟨⟨(i, j), h⟩⟩

/-- A map from `F ((X₁ ⊗ X₂)^n)` is determined by its values on the summands. -/
theorem map_tensorObj_ext {A : D} {f g : F.obj (tensorObj X₁ X₂ n) ⟶ A}
    (h : ∀ (i j : I) (hij : i + j = n),
      F.map (ιTensorObj X₁ X₂ i j n hij) ≫ f = F.map (ιTensorObj X₁ X₂ i j n hij) ≫ g) : f = g :=
  (isColimitMapCoconeTensorObj F X₁ X₂ n).hom_ext fun ⟨⟨(i, j), hij⟩⟩ ↦ h i j hij

end CategoryTheory.GradedObject.Monoidal
