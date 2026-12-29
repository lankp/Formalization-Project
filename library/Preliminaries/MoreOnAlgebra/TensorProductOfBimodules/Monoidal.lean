/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Monoidal

/-!
# Extension of scalars and tensor products of complexes on elements

AxiomMath's isomorphism `CochainComplex.ExtendScalars.extendScalarsMonoidalIso` between the tensor
product of the extensions of scalars of two complexes and the extension of scalars of their tensor
product is described on the pure tensors `1 ⊗ (y ⊗ l)`.

## Main results

* `CochainComplex.ExtendScalars.extendScalarsMonoidalIso_inv_f_mk`: the inverse on pure tensors.
-/

public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

variable {S T : Type u} [CommRing S] [CommRing T] (g : S →+* T)

/-- The inverse of the isomorphism `(T ⊗[S] K) ⊗[T] (T ⊗[S] L) ≅ T ⊗[S] (K ⊗[S] L)` of complexes
sends `1 ⊗ (y ⊗ l)` to `(1 ⊗ y) ⊗ (1 ⊗ l)`. -/
lemma extendScalarsMonoidalIso_inv_f_mk (K L : CochainComplex (ModuleCat.{u} S) ℤ)
    (i j n : ℤ) (h : i + j = n) (y : K.X i) (l : L.X j) :
    (extendScalarsMonoidalIso g K L).inv.f n (ExtendScalars.mk g 1
        (HomologicalComplex.ιTensorObj K L i j n h (y ⊗ₜ[S] l))) =
      HomologicalComplex.ιTensorObj ((mapCochainComplex g).obj K) ((mapCochainComplex g).obj L)
        i j n h (ExtendScalars.mk g 1 y ⊗ₜ[T] ExtendScalars.mk g 1 l) := by
  let F := extendScalars.{u, u, u} g
  let t : (F.obj (K.X i) ⊗ F.obj (L.X j) : ModuleCat.{u} T) :=
    ExtendScalars.mk g 1 y ⊗ₜ[T] ExtendScalars.mk g 1 l
  have hμ : Functor.LaxMonoidal.μ F (K.X i) (L.X j) t = ExtendScalars.mk g 1 (y ⊗ₜ[S] l) :=
    (congrArg _ (extendScalars_δ_tmul g (K.X i) (L.X j) y l).symm).trans
      (congrArg (fun q ↦ q (ExtendScalars.mk g 1 (y ⊗ₜ[S] l)))
        (Functor.Monoidal.δ_μ F (K.X i) (L.X j)))
  have h₁ := congrArg (fun q ↦ q t) (ι_extendScalarsMonoidalIso_hom g K L n i j h)
  have h₂ : (extendScalarsMonoidalIso g K L).hom.f n
      (HomologicalComplex.ιTensorObj ((mapCochainComplex g).obj K) ((mapCochainComplex g).obj L)
        i j n h t) = ExtendScalars.mk g 1 (HomologicalComplex.ιTensorObj K L i j n h (y ⊗ₜ[S] l)) :=
    h₁.trans ((congrArg (F.map _) hμ).trans (ExtendScalars.map_mk g _ _ _))
  have h₃ := congrArg (fun q ↦ q (HomologicalComplex.ιTensorObj ((mapCochainComplex g).obj K)
    ((mapCochainComplex g).obj L) i j n h t))
      (HomologicalComplex.congr_hom (extendScalarsMonoidalIso g K L).hom_inv_id n)
  exact (congrArg _ h₂.symm).trans h₃

end CochainComplex.ExtendScalars
