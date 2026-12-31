/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ZeroDifferentialCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# A complex with zero differentials is the direct sum of its terms

Let `F : ℤ → A` be a family of objects of a preadditive category. The complex with `F n` in degree
`n` and zero differentials is the coproduct of the complexes with `F n` alone in degree `n`. If the
localization functor preserves coproducts indexed by `ℤ`, the same holds in the derived category.

## Main definitions

* `CochainComplex.zeroDifferentialComplex`: the complex with zero differentials.
* `CochainComplex.singleInj`: the morphism to it from the complex with `F n` in degree `n`.
* `CochainComplex.isColimitCofan`: these morphisms form a colimit cofan.
* `CochainComplex.derivedCoproductIso`: the isomorphism in the derived category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w' w v' v u' u

namespace CategoryTheory.Limits

/-- A functor that preserves coproducts indexed by `ULift J` preserves those indexed by `J`. -/
theorem preservesColimitsOfShape_discrete_shrink {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (G : C ⥤ D) (J : Type w)
    [PreservesColimitsOfShape (Discrete (ULift.{w'} J)) G] :
    PreservesColimitsOfShape (Discrete J) G :=
  preservesColimitsOfShape_of_equiv
    (Discrete.equivalence Equiv.ulift : Discrete (ULift.{w'} J) ≌ _) G

end CategoryTheory.Limits

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The complex with `F n` in degree `n` and zero differentials. -/
def zeroDifferentialComplex (F : ℤ → A) : CochainComplex A ℤ where
  X := F
  d _ _ := 0

/-- The term of degree `n` of the complex is `F n`. -/
theorem zeroDifferentialComplex_X (F : ℤ → A) (n : ℤ) :
    (zeroDifferentialComplex F).X n = F n := rfl

/-- The differentials of the complex are zero. -/
@[simp]
theorem zeroDifferentialComplex_d (F : ℤ → A) (n m : ℤ) :
    (zeroDifferentialComplex F).d n m = 0 := rfl

variable [HasZeroObject A]

/-- The morphism from the complex with `F n` in degree `n` to the complex with zero differentials
that is the identity in degree `n`. -/
def singleInj (F : ℤ → A) (n : ℤ) :
    (CochainComplex.singleFunctor A n).obj (F n) ⟶ zeroDifferentialComplex F :=
  HomologicalComplex.mkHomFromSingle
    (eqToHom (zeroDifferentialComplex_X F n).symm) (fun _ _ ↦ by simp)

/-- In degree `n` the morphism `singleInj F n` is the identity of `F n`. -/
@[simp]
theorem singleInj_f_self (F : ℤ → A) (n : ℤ) :
    (singleInj F n).f n = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (F n)).hom ≫
      eqToHom (zeroDifferentialComplex_X F n).symm := by
  rw [singleInj, HomologicalComplex.mkHomFromSingle_f]

/-- The complex with zero differentials given by `F` is the coproduct of the complexes with `F n` in
degree `n`. -/
def isColimitCofan (F : ℤ → A) :
    IsColimit (Cofan.mk (zeroDifferentialComplex F) (singleInj F) :
      Cofan fun n : ℤ ↦ (CochainComplex.singleFunctor A n).obj (F n)) :=
  Cofan.IsColimit.mk _
    (fun t ↦
      { f := fun m ↦ eqToHom (zeroDifferentialComplex_X F m) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m (F m)).inv ≫ (t.inj m).f m
        comm' := fun i j _ ↦ by simp })
    (fun t j ↦ HomologicalComplex.from_single_hom_ext (by simp))
    (fun t m hm ↦ by
      ext k
      have h := HomologicalComplex.congr_hom (hm k) k
      simp only [cofan_mk_inj, HomologicalComplex.comp_f, singleInj_f_self] at h
      dsimp only
      rw [← h]
      simp)

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- If the localization functor preserves coproducts indexed by `ℤ`, then the complex with zero
differentials given by `F` is, in the derived category, the coproduct of the objects `F n[-n]`. -/
def derivedIsColimitCofan (F : ℤ → A)
    [PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := A))] :
    IsColimit (Cofan.mk (DerivedCategory.Q.obj (zeroDifferentialComplex F))
        (fun n ↦ DerivedCategory.Q.map (singleInj F n)) :
      Cofan fun n : ℤ ↦ (DerivedCategory.singleFunctor A n).obj (F n)) :=
  isColimitCofanMkObjOfIsColimit DerivedCategory.Q _ _ (isColimitCofan F)

/-- In the derived category the coproduct of the objects `F n[-n]` is the complex with zero
differentials given by `F`. -/
def derivedCoproductIso (F : ℤ → A)
    [PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := A))]
    [HasCoproduct fun n : ℤ ↦ (DerivedCategory.singleFunctor A n).obj (F n)] :
    (∐ fun n : ℤ ↦ (DerivedCategory.singleFunctor A n).obj (F n)) ≅
      DerivedCategory.Q.obj (zeroDifferentialComplex F) :=
  colimit.isoColimitCocone ⟨_, derivedIsColimitCofan F⟩

end Derived

end CochainComplex
