/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/DevissageOnAnySite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statement on abelian
categories; docstrings.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction

/-!
# Natural transformations that are invertible on bounded complexes

Let `A` be an abelian category, `U` an object of `A` and `α : F ⟶ G` a natural transformation of
exact functors on `D(A)`. If `α` is invertible at `U[i]` for all `i`, then it is invertible at every
bounded complex whose terms are retracts of finite direct sums of copies of `U`.

## Main results

* `CategoryTheory.NatTrans.isIso_app_shift_of_retract_biproduct`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.CategoryTheory.ComponentwiseInvertibility
open DCAG.DerivedCategory.BoundedInduction

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Let `α : F ⟶ G` be a natural transformation of exact functors on `D(A)` that is invertible at
`U` placed in every degree. Then `α` is invertible at every shift of a bounded complex whose terms
are retracts of finite direct sums of copies of `U`. -/
theorem CategoryTheory.NatTrans.isIso_app_shift_of_retract_biproduct {A : Type*} [Category* A]
    [Abelian A] [HasDerivedCategory A] {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : DerivedCategory A ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated]
    [G.IsTriangulated] (α : F ⟶ G) (U : A)
    (hunit : ∀ i : ℤ, IsIso (α.app ((DerivedCategory.singleFunctor A i).obj U)))
    (K : CochainComplex A ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hterm : ∀ i : ℤ, ∃ m : ℕ, Nonempty (Retract (K.X i) (⨁ fun _ : Fin m ↦ U))) :
    ∀ n : ℤ, IsIso (α.app ((DerivedCategory.Q.obj K)⟦n⟧)) := by
  have hshift : ∀ i n : ℤ,
      IsIso (α.app (((DerivedCategory.singleFunctor A i).obj U)⟦n⟧)) := fun i n ↦
    (α.isIso_app_iff_of_iso (((DerivedCategory.singleFunctors A).shiftIso
      n (i - n) i (by lia)).app U)).mpr (hunit (i - n))
  apply property_of_bounded_complex (fun X ↦ ∀ n : ℤ, IsIso (α.app (X⟦n⟧)))
  · intro X Y e h n
    exact (α.isIso_app_iff_of_iso ((shiftFunctor _ n).mapIso e)).mp (h n)
  · intro X hX n
    exact IsZero.isIso (F.map_isZero ((shiftFunctor _ n).map_isZero hX))
      (G.map_isZero ((shiftFunctor _ n).map_isZero hX)) _
  · intro S hS h₁ h₃
    exact isIso_app_middle_of_all_shifts F G α (DerivedCategory.triangleOfSES hS)
      (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃
  · exact hK
  · intro i n
    let H := DerivedCategory.singleFunctor A i ⋙ shiftFunctor _ n
    let β := Functor.whiskerLeft H α
    obtain ⟨m, ⟨r⟩⟩ := hterm i
    exact isIso_app_of_splitRetract (H ⋙ F) (H ⋙ G) β r.i r.r r.retract
      (isIso_app_of_biproduct (H ⋙ F) (H ⋙ G) (fun _ : Fin m ↦ U) β fun _ ↦ hshift i n)

end
