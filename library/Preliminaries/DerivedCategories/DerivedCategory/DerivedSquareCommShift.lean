/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedSquareCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedSquare
public import Preliminaries.DerivedCategories.HomotopyCategory.InducedCommShift
public import Preliminaries.DerivedCategories.ConnectingMorphismNatTrans
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules

/-!
# The total right derived functor is triangulated

## Main results

* `DCAG.Homology.DerivedSquare.totalRightDerived_isTriangulated`: the right derived functor
  `RG : D(A) ⥤ D(B)` of an additive functor `G` on a Grothendieck abelian category `A` is
triangulated.  -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe wA wB vA vB uA uB wG

namespace DCAG.Homology.DerivedSquare

variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The right derived functor `RG : D(A) ⥤ D(B)` of an additive functor `G` on a Grothendieck
abelian category `A` is triangulated. -/
instance totalRightDerived_isTriangulated (G : A ⥤ B) [G.Additive]
    [(G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    (totalRightDerived G).IsTriangulated :=
  DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
    DCAG.Cohomology.Localization.enoughKInjectives
    (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) (totalRightDerived G)
    (totalRightDerivedUnit G)

end DCAG.Homology.DerivedSquare

end
