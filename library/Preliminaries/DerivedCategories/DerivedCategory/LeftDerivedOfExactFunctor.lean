/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/LeftDerivedOfExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The left derived functor of an exact functor

Let `F : A ⥤ B` be an additive functor of abelian categories that is isomorphic to an exact functor
`G`.  Then a left derived functor of `F` on `D(A)` is `G.mapDerivedCategory`.

## Main definitions

* `DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso`: this isomorphism.
* `DCAG.Homology.leftDerivedIsoMapDerivedCategory`: the case `F = G`.

## Main results

* `DCAG.Homology.isLE_mapDerivedCategory_obj`: for `F` exact, `F.mapDerivedCategory` preserves
  `D^{≤ n}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Homology

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

/-- If `F` is isomorphic to an exact functor `G`, then a left derived functor of `F` is isomorphic
to `G.mapDerivedCategory`. -/
def leftDerivedIsoMapDerivedCategoryOfIso
    (F G : A ⥤ B) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (e : F ≅ G) :
    LF ≅ G.mapDerivedCategory :=
  let η : DerivedCategory.Qh ⋙ G.mapDerivedCategory ≅
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
    G.mapDerivedCategoryFactorsh ≪≫
      Functor.isoWhiskerRight (mapHomotopyCategoryIso e.symm (ComplexShape.up ℤ))
        DerivedCategory.Qh
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) G.mapDerivedCategory η
  Functor.leftDerivedUnique G.mapDerivedCategory LF α η.hom
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

/-- A left derived functor of an exact functor `F` is isomorphic to `F.mapDerivedCategory`. -/
def leftDerivedIsoMapDerivedCategory
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    LF ≅ F.mapDerivedCategory :=
  leftDerivedIsoMapDerivedCategoryOfIso F F LF α (Iso.refl F)

/-- For an exact functor `F`, the functor `F.mapDerivedCategory` preserves `D^{≤ n}`. -/
@[sga "6 I 2.13" "special case"]
theorem isLE_mapDerivedCategory_obj
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : DerivedCategory A) (n : ℤ) [DerivedCategory.IsLE E n] :
    DerivedCategory.IsLE (F.mapDerivedCategory.obj E) n := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (F.map_isZero (DerivedCategory.isZero_of_isLE E n i hi)).of_iso
    ((F.mapDerivedCategoryHomologyIso i).app E)

end DCAG.Homology

end
