/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence

/-!
# Ext groups along an equivalence

An equivalence `F : A ⥤ B` of abelian categories induces isomorphisms
`Ext ⁿ (X, Y) ≅ Ext ⁿ (F (X), F (Y))` of the Ext groups that are defined by the derived categories.

## Main definitions

* `CategoryTheory.ShiftedHom.mapAddEquiv`: the isomorphism `Hom(X, Y⟦n⟧) ≅ Hom(F (X), F (Y)⟦n⟧)` for
  an equivalence of categories with shifts.
* `CategoryTheory.Abelian.zExt.mapAddEquiv`: the isomorphism of Ext groups of objects of `A`.
* `CategoryTheory.Abelian.zExt.congrAddEquiv`: isomorphic objects have isomorphic Ext groups.

## References

* [Stacks Project, Tag 06XQ](https://stacks.math.columbia.edu/tag/06XQ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

/-- An equivalence between preadditive categories with binary products is additive. -/
theorem Functor.additive_of_isEquivalence {A : Type*} [Category* A] {B : Type*} [Category* B]
    [Preadditive A] [Preadditive B] [HasBinaryProducts A] (F : A ⥤ B) [F.IsEquivalence] :
    F.Additive :=
  have : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    (Adjunction.isEquivalencePreservesLimits.{0, 0} F).preservesLimitsOfShape
  F.additive_of_preserves_binary_products

namespace ShiftedHom

variable {A : Type*} [Category* A] [Preadditive A] [HasShift A ℤ]

/-- The isomorphism `Hom(X, Y⟦n⟧) ≅ Hom(F (X), F (Y)⟦n⟧)` for an additive equivalence `F` that
commutes with the shift.  It is `CategoryTheory.ShiftedHom.map`. -/
def mapAddEquiv {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ] (F : A ⥤ B)
    [F.IsEquivalence] [F.CommShift ℤ] [F.Additive] (X Y : A) (n : ℤ) :
    ShiftedHom X Y n ≃+ ShiftedHom (F.obj X) (F.obj Y) n where
  toEquiv := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans
    ((F.commShiftIso n).app Y).homToEquiv
  map_add' x y := by
    simp [Functor.FullyFaithful.homEquiv_apply, Functor.map_add, Iso.homToEquiv]

/-- Isomorphisms `X ≅ X'` and `Y ≅ Y'` induce an isomorphism `Hom(X, Y⟦n⟧) ≅ Hom(X', Y'⟦n⟧)`. -/
def congrAddEquiv {X X' Y Y' : A} (i : X ≅ X') (j : Y ≅ Y') (n : ℤ) :
    ShiftedHom X Y n ≃+ ShiftedHom X' Y' n where
  toEquiv := Iso.homCongr i ((shiftFunctor A n).mapIso j)
  map_add' x y := by simp [Iso.homCongr]

end ShiftedHom

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The isomorphism `Ext ⁿ (K, L) ≅ Ext ⁿ (F (K), F (L))` for objects of the derived category and an
equivalence `F` of abelian categories. -/
def DerivedCategory.Ext.mapAddEquiv {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [F.IsEquivalence] (K L : DerivedCategory A) (n : ℤ) :
    DerivedCategory.Ext K L n ≃+
      DerivedCategory.Ext (F.mapDerivedCategory.obj K) (F.mapDerivedCategory.obj L) n :=
  letI := DCAG.Injectives.mapDerivedCategory_isEquivalence F
  ShiftedHom.mapAddEquiv F.mapDerivedCategory K L n

namespace Abelian.zExt

/-- Isomorphisms `X ≅ X'` and `Y ≅ Y'` induce an isomorphism `Ext ⁿ (X, Y) ≅ Ext ⁿ (X', Y')`. -/
def congrAddEquiv {X X' Y Y' : A} (i : X ≅ X') (j : Y ≅ Y') (n : ℤ) :
    Abelian.zExt X Y n ≃+ Abelian.zExt X' Y' n :=
  ShiftedHom.congrAddEquiv ((DerivedCategory.singleFunctor A 0).mapIso i)
    ((DerivedCategory.singleFunctor A 0).mapIso j) n

/-- The isomorphism `Ext ⁿ (X, Y) ≅ Ext ⁿ (F (X), F (Y))` for an equivalence `F` of abelian
categories. -/
def mapAddEquiv {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [F.IsEquivalence] (X Y : A) (n : ℤ) :
    Abelian.zExt X Y n ≃+ Abelian.zExt (F.obj X) (F.obj Y) n :=
  (DerivedCategory.Ext.mapAddEquiv F _ _ n).trans
    (ShiftedHom.congrAddEquiv ((F.mapDerivedCategorySingleFunctor 0).app X)
      ((F.mapDerivedCategorySingleFunctor 0).app Y) n)

end Abelian.zExt

end CategoryTheory
