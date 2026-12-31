/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf

/-!
# The total right derived functor on unbounded derived categories

## Main definitions

* `DCAG.Homology.DerivedSquare.totalRightDerived`: the right derived functor `RG : D(A) ⥤ D(B)` of
  an additive functor `G : A ⥤ B` between abelian categories, when it exists.
* `DCAG.Homology.DerivedSquare.totalRightDerivedUnit`: the natural transformation from `G`, applied
  to complexes, to `RG`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe wA wB vA vB uA uB wG

namespace DCAG.Homology.DerivedSquare

variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The right derived functor `RG : D(A) ⥤ D(B)` of an additive functor `G : A ⥤ B` between abelian
categories. -/
abbrev totalRightDerived (G : A ⥤ B) [G.Additive]
    [(G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    DerivedCategory A ⥤ DerivedCategory B :=
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

/-- The natural transformation from `G`, applied to complexes, to the right derived functor `RG`. -/
abbrev totalRightDerivedUnit (G : A ⥤ B) [G.Additive]
    [(G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ totalRightDerived G :=
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

end DCAG.Homology.DerivedSquare

end
