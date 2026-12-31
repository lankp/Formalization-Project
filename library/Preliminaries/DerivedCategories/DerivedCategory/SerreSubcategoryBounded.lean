/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategoryBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The bounded derived categories are localizing for `D_B(A)`

Let `B` be a weak Serre subcategory of an abelian category `A`.  By truncation, `D⁺(A)` is right
localizing for `D_B(A)` in the sense of Verdier, `D⁻(A)` is left localizing, and so are the bounded
objects inside `D⁺(A)`.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryBounded`: an exact functor on the bounded derived
  categories.

## Main results

* `DerivedCategoryB.isVerdierRightLocalizing_plus`,
  `DerivedCategoryB.isVerdierLeftLocalizing_minus`,
  `DerivedCategoryB.isVerdierLeftLocalizing_minus_inverseImage_plus`: the statements above.

## References

* [Stacks project, Tag 06XM](https://stacks.math.columbia.edu/tag/06XM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The action of an exact functor on the bounded derived categories. -/
def mapDerivedCategoryBounded : DerivedCategory.Bounded C ⥤ DerivedCategory.Bounded D :=
  DerivedCategory.TStructure.t.bounded.lift (DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory)
    (fun X ↦ by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
      have : X.obj.IsLE b := hb
      exact ⟨⟨a, F.isGE_obj_mapDerivedCategory X.obj a ha⟩,
        ⟨b, DCAG.Homology.isLE_mapDerivedCategory_obj F X.obj b⟩⟩)

end CategoryTheory.Functor

/-! ### Localizing subcategories -/

namespace DerivedCategoryB

open DerivedCategory ObjectProperty WeakSerre

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  (B : ObjectProperty A) [B.IsWeakSerreClass]

/-- `D⁺(A)` is right localizing for `D_B(A)`. -/
instance isVerdierRightLocalizing_plus :
    (TStructure.t : TStructure (DerivedCategory A)).plus.IsVerdierRightLocalizing
      (derivedCategoryB B) where
  fac {X Y} f hX hY := by
    obtain ⟨n, hn⟩ := hY
    have := hn
    exact ⟨(TStructure.t.truncGE n).obj X, (TStructure.t.truncGEπ n).app X,
      TStructure.t.descTruncGE f n, ⟨n, inferInstance⟩,
      derivedCategoryB_truncGE_obj B (isWeakSerre_of_isWeakSerreClass B) n X hX,
      TStructure.t.π_descTruncGE f n⟩

/-- `D⁻(A)` is left localizing for `D_B(A)`. -/
instance isVerdierLeftLocalizing_minus :
    (TStructure.t : TStructure (DerivedCategory A)).minus.IsVerdierLeftLocalizing
      (derivedCategoryB B) where
  fac {X Y} f hX hY := by
    obtain ⟨n, hn⟩ := hX
    have := hn
    exact ⟨(TStructure.t.truncLE n).obj Y, TStructure.t.liftTruncLE f n,
      (TStructure.t.truncLEι n).app Y, ⟨n, inferInstance⟩,
      derivedCategoryB_truncLT_obj B (isWeakSerre_of_isWeakSerreClass B) (n + 1) Y hY,
      TStructure.t.liftTruncLE_ι f n⟩

/-- Inside `D⁺(A)`, the bounded above objects are left localizing for `D⁺_B(A)`. -/
instance isVerdierLeftLocalizing_minus_inverseImage_plus :
    ((TStructure.t : TStructure (DerivedCategory A)).minus.inverseImage
      (Plus.ι (C := A))).IsVerdierLeftLocalizing ((derivedCategoryB B).inverseImage Plus.ι) where
  fac {X Y} f hX hY := by
    obtain ⟨n, hn⟩ := hX
    obtain ⟨m, hm⟩ := Y.property
    have : TStructure.t.IsLE X.obj n := hn
    have := hm
    let Z : Plus A := ⟨(TStructure.t.truncLE n).obj Y.obj, ⟨m, inferInstance⟩⟩
    exact ⟨Z, ObjectProperty.homMk (TStructure.t.liftTruncLE f.hom n),
      ObjectProperty.homMk ((TStructure.t.truncLEι n).app Y.obj),
      ⟨n, (inferInstance : TStructure.t.IsLE ((TStructure.t.truncLE n).obj Y.obj) n)⟩,
      derivedCategoryB_truncLT_obj B (isWeakSerre_of_isWeakSerreClass B) (n + 1) Y.obj hY,
      ObjectProperty.hom_ext _ (TStructure.t.liftTruncLE_ι f.hom n)⟩

end DerivedCategoryB

