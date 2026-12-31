/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaTriangles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect

/-!
# The projection morphism and distinguished triangles

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. Suppose that
`Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism at all shifts of two vertices of a
distinguished triangle of `D(O_Y)`. Then it is one at all shifts of the third.

## Main results

* `DCAG.Cohomology.ProjectionFormulaTriangles.isIso_app_shifts_triangle`: the statement for natural
  transformations of exact functors.
* `DCAG.Cohomology.ProjectionFormulaTriangles.isIso_projectionFormulaMap_triangle`: the statement
  for the projection morphism.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.Cohomology.ProjectionFormulaPerfect
open DCAG.CategoryTheory.ComponentwiseInvertibility
open DCAG.DerivedTensor.RingedSite

universe u

noncomputable section

namespace DCAG.Cohomology.ProjectionFormulaTriangles

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf
attribute [local instance_reducible] AlgebraicGeometry.SheafedSpace.sheaf

/-! ### Natural transformations of exact functors -/

/-- Invertibility of a natural transformation at every shift of an object gives invertibility at
an iterated shift of it: `K⟦a⟧⟦b⟧ ≅ K⟦a + b⟧`. -/
private theorem isIso_app_shift_comp {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    {F G : C ⥤ D} (α : F ⟶ G) {K : C} (h : ∀ n : ℤ, IsIso (α.app (K⟦n⟧))) (a b : ℤ) :
    IsIso (α.app ((K⟦a⟧)⟦b⟧)) :=
  (α.isIso_app_iff_of_iso ((shiftFunctorAdd C a b).app K)).1 (h (a + b))

/-- Invertibility of a natural transformation at every shift of `K⟦a⟧` gives invertibility at
every shift of `K`: the shift by `n` of `K` is the shift by `n - a` of `K⟦a⟧`. -/
private theorem isIso_app_shifts_of_shifts_shift {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] {F G : C ⥤ D} (α : F ⟶ G) {K : C} (a : ℤ)
    (h : ∀ n : ℤ, IsIso (α.app ((K⟦a⟧)⟦n⟧))) (n : ℤ) :
    IsIso (α.app (K⟦n⟧)) :=
  (α.isIso_app_iff_of_iso ((shiftFunctorAdd' C a (n - a) n (by lia)).app K)).2 (h (n - a))

/-- Let `τ : F ⟶ G` be a natural transformation of exact functors and `T` a distinguished triangle.
If `τ` is an isomorphism at all shifts of two vertices of `T`, then it is one at all shifts of the
third. -/
theorem isIso_app_shifts_triangle {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F G : C ⥤ D) (hFs : F.CommShift ℤ) (hGs : G.CommShift ℤ)
    (hFt : letI := hFs; F.IsTriangulated) (hGt : letI := hGs; G.IsTriangulated)
    (α : F ⟶ G) (T : Triangle C) (hT : T ∈ distinguishedTriangles) :
    ((∀ n : ℤ, IsIso (α.app (T.obj₁⟦n⟧))) → (∀ n : ℤ, IsIso (α.app (T.obj₂⟦n⟧))) →
        ∀ n : ℤ, IsIso (α.app (T.obj₃⟦n⟧))) ∧
      ((∀ n : ℤ, IsIso (α.app (T.obj₁⟦n⟧))) → (∀ n : ℤ, IsIso (α.app (T.obj₃⟦n⟧))) →
        ∀ n : ℤ, IsIso (α.app (T.obj₂⟦n⟧))) ∧
      ((∀ n : ℤ, IsIso (α.app (T.obj₂⟦n⟧))) → (∀ n : ℤ, IsIso (α.app (T.obj₃⟦n⟧))) →
        ∀ n : ℤ, IsIso (α.app (T.obj₁⟦n⟧))) := by
  let := hFs
  let := hGs
  let := hFt
  let := hGt
  have third (S : Triangle C) (hS : S ∈ distinguishedTriangles)
      (h₁ : ∀ n : ℤ, IsIso (α.app (S.obj₁⟦n⟧)))
      (h₂ : ∀ n : ℤ, IsIso (α.app (S.obj₂⟦n⟧))) (n : ℤ) :
      IsIso (α.app (S.obj₃⟦n⟧)) :=
    isIso_app_third_of_distinguished F G α ((shiftFunctor (Triangle C) n).obj S)
      (S.shift_distinguished hS n) (h₁ n) (h₂ n)
      (isIso_app_shift_comp α h₁ n 1) (isIso_app_shift_comp α h₂ n 1)
  refine ⟨third T hT, ?_, ?_⟩
  · intro h₁ h₃
    exact isIso_app_shifts_of_shifts_shift α 1
      (third T.rotate.rotate (rot_of_distTriang _ (rot_of_distTriang T hT)) h₃
        (isIso_app_shift_comp α h₁ 1))
  · intro h₂ h₃
    exact isIso_app_shifts_of_shifts_shift α 1
      (third T.rotate (rot_of_distTriang T hT) h₂ h₃)

/-! ### The projection morphism -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. Let `E` be in `D(O_X)` and `T` a
distinguished triangle of `D(O_Y)`. If `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism at all
shifts of two vertices of `T`, then it is one at all shifts of the third. -/
theorem isIso_projectionFormulaMap_triangle
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (T : CategoryTheory.Pretriangulated.Triangle
      (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))))
    (hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles) :
    ((∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₁⟦n⟧))) →
        (∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₂⟦n⟧))) →
        ∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₃⟦n⟧))) ∧
      ((∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₁⟦n⟧))) →
        (∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₃⟦n⟧))) →
        ∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₂⟦n⟧))) ∧
      ((∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₂⟦n⟧))) →
        (∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₃⟦n⟧))) →
        ∀ n : ℤ, IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E
          (T.obj₁⟦n⟧))) :=
  isIso_app_shifts_triangle (projectionFormulaSource f E) (projectionFormulaTarget f E)
    ((canonicalDerivedTensorProduct Y.sheaf).commShift_right _)
    (projectionFormulaTargetCommShift f E)
    ((canonicalDerivedTensorProduct Y.sheaf).exact_right _)
    (projectionFormulaTarget_isTriangulated f E)
    (projectionFormulaTransformation f E) T hT

end DCAG.Cohomology.ProjectionFormulaTriangles

end

end
