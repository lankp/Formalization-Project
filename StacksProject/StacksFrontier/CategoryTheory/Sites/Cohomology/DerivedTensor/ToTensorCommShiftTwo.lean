/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.Algebra.Homology.MapBifunctorReg
public import StacksFrontier.CategoryTheory.Shift.CommShiftTwoPostcomp
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.CurriedToTotal
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Interface
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.OnARingedSite

/-!
# The compatibility of the canonical map of a derived tensor product datum with the shifts

A derived tensor product datum on a ringed site (`Stacks.SheafOfModules.DerivedTensorProduct`,
or `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct` over the structure sheaf, Stacks 06YU)
carries a bifunctor `tensor` with a commutation `commShift₂` with the shifts in both variables,
and the canonical map `toTensor K L : Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH. The total
tensor complex `Tot(- ⊗_O -)` commutes with the shifts in both variables by Mathlib's
`CategoryTheory.Functor.map₂CochainComplex`, with the sign `(-1)^{pq}` of More on Algebra,
Section 0FNG on the second variable. The condition stated here is that `toTensor` commutes with
these shifts: for every `n`, the square formed by `toTensor K[n] L`, `toTensor K L` shifted, the
commutation of `tensor` and that of `Tot`, commutes, and likewise in the second variable. Nothing
in the other fields of a datum forces it, so it is a field of its own, `toTensor_commShift₂`, and
`toTensorCommShift₂` reads it in the form stated here.

## Main definitions

* `Stacks.SheafOfModules.DerivedTensorProduct.curriedToTensor`,
  `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.curriedToTensor`: `toTensor` as a natural
  transformation of curried bifunctors on complexes.
* `Stacks.SheafOfModules.DerivedTensorProduct.ToTensorCommShift₂`,
  `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.ToTensorCommShift₂`: the condition, as
  `CategoryTheory.NatTrans.CommShift₂Int` of that transformation.

## Main results

* `Stacks.SheafOfModules.DerivedTensorProduct.toTensorCommShift₂`,
  `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.toTensorCommShift₂`: every datum
  satisfies the condition.

## Implementation notes

The source `(K, L) ↦ tensor(Q K, Q L)` carries the commutation of `tensor` with the shifts
precomposed with that of `Q` (Mathlib's `CategoryTheory.Functor.CommShift₂.precomp₁` and
`precomp₂`); the target `(K, L) ↦ Q Tot(K ⊗ L)` carries that of `Tot` postcomposed with `Q`
(`CategoryTheory.Functor.CommShift₂.postcompInt`). `Stacks.SheafOfModules.Tensor.tensorComplex`
is a plain definition, so its commutation with the shifts is supplied explicitly as that of the
copy `CategoryTheory.Functor.map₂HomologicalComplexReg` it unfolds to. This is the form
AxiomMath uses on a ringed space
(`Stacks.Cohomology.DerivedPullbackTensor.DerivedToTensorCommShift₂`).

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w d

/-! ### Over a ringed site -/

namespace Stacks.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry.RingedSite

variable {X : AlgebraicGeometry.RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (Modules.{u, v, w} X)]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctorReg K L (Stacks.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- The canonical map `toTensor K L : Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of a datum, as a natural
transformation of curried bifunctors on complexes. -/
def curriedToTensor (T : DerivedTensorProduct.{u, v, w, d} X) :
    DerivedCategory.Q ⋙ T.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      Stacks.SheafOfModules.Tensor.tensorComplex X.O ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  Stacks.DerivedTensor.curriedToTotal DerivedCategory.Q T.tensor
    (Stacks.SheafOfModules.Tensor.tensorComplex X.O) T.toTensor
    (fun f L ↦ by
      have h := T.toTensor_naturality f (𝟙 L)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h)
    (fun K _ _ g ↦ by
      have h := T.toTensor_naturality (𝟙 K) g
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h)

@[simp]
theorem curriedToTensor_app_app (T : DerivedTensorProduct.{u, v, w, d} X)
    (K L : CochainComplex (Modules.{u, v, w} X) ℤ) :
    (T.curriedToTensor.app K).app L = T.toTensor K L :=
  rfl

/-- **The canonical map of a datum commutes with the shifts in each variable**: `toTensor`,
as a natural transformation of curried bifunctors on complexes, is compatible with the
commutation `commShift₂` of `tensor` with the shifts and with Mathlib's commutation of the total
tensor complex with the shifts, both precomposed or postcomposed with `Q`. -/
def ToTensorCommShift₂ (T : DerivedTensorProduct.{u, v, w, d} X) : Prop :=
  letI := T.commShift₂
  letI : (Stacks.SheafOfModules.Tensor.tensorComplex X.O).CommShift₂Int :=
    Functor.map₂HomologicalComplexReg_commShift₂Int _
  NatTrans.CommShift₂Int T.curriedToTensor


/-- **Every datum satisfies the shift condition**: it is the field `toTensor_commShift₂`. -/
theorem toTensorCommShift₂ (T : DerivedTensorProduct.{u, v, w, d} X) :
    T.ToTensorCommShift₂ :=
  T.toTensor_commShift₂

end Stacks.SheafOfModules.DerivedTensorProduct

/-! ### Over the structure sheaf of a small site -/

namespace Stacks.DerivedTensor.RingedSite.DerivedTensorProduct

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  {R : Sheaf J CommRingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Modules R)]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctorReg K L
      (Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R) (ComplexShape.up ℤ)]

/-- The canonical map `toTensor K L : Q K ⊗^L Q L ⟶ Q Tot(K ⊗_R L)` of a datum, as a natural
transformation of curried bifunctors on complexes. -/
def curriedToTensor (T : DerivedTensorProduct R) :
    DerivedCategory.Q ⋙ T.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      Stacks.SheafOfModules.Tensor.tensorComplex R ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  Stacks.DerivedTensor.curriedToTotal DerivedCategory.Q T.tensor
    (Stacks.SheafOfModules.Tensor.tensorComplex R) T.toTensor
    (fun f L ↦ by
      have h := T.toTensor_naturality f (𝟙 L)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h)
    (fun K _ _ g ↦ by
      have h := T.toTensor_naturality (𝟙 K) g
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h)

@[simp]
theorem curriedToTensor_app_app (T : DerivedTensorProduct R) (K L : CochainComplex (Modules R) ℤ) :
    (T.curriedToTensor.app K).app L = T.toTensor K L :=
  rfl

/-- **The canonical map of a datum commutes with the shifts in each variable**: `toTensor`,
as a natural transformation of curried bifunctors on complexes, is compatible with the
commutation `commShift₂` of `tensor` with the shifts and with Mathlib's commutation of the total
tensor complex with the shifts, both precomposed or postcomposed with `Q`. -/
def ToTensorCommShift₂ (T : DerivedTensorProduct R) : Prop :=
  letI := T.commShift₂
  letI : (Stacks.SheafOfModules.Tensor.tensorComplex R).CommShift₂Int :=
    Functor.map₂HomologicalComplexReg_commShift₂Int _
  NatTrans.CommShift₂Int T.curriedToTensor


/-- **Every datum satisfies the shift condition**: it is the field `toTensor_commShift₂`. -/
theorem toTensorCommShift₂ (T : DerivedTensorProduct R) :
    T.ToTensorCommShift₂ :=
  T.toTensor_commShift₂

end Stacks.DerivedTensor.RingedSite.DerivedTensorProduct
