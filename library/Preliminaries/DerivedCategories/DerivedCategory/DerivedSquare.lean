/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf

/-!
# Deriving a square of an additive functor and an exact one

Let `A`, `A'`, `B`, `B'` be abelian categories with derived categories, `A` Grothendieck abelian,
let `F : A ⥤ B`, `F' : A' ⥤ B'` be additive functors with total right derived functors `RF`,
`RF'` on the unbounded derived categories, and let `E : A ⥤ A'`, `E' : B ⥤ B'` be exact. A
natural transformation

`c : F ⋙ E' ⟶ E ⋙ F'`

induces a natural transformation

`derivedSquare c : RF ⋙ E'.mapDerivedCategory ⟶ E.mapDerivedCategory ⋙ RF'`,

the base change map of [Stacks, Tag 0A2A] and [Stacks, Tag 07A7] for an arbitrary square.

## References

* [Stacks Project, Tag 0A2A](https://stacks.math.columbia.edu/tag/0A2A)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteCohomologyPresheaf (totalRightDerivedCompUnit
  isRightDerivedFunctor_totalRightDerived_comp totalRightDerivedCompUnit_app)

universe wA wA' wB wB' vA vA' vB vB' uA uA' uB uB' wG

namespace DCAG.Homology.DerivedSquare

variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wA} A]
  {A' : Type uA'} [Category.{vA'} A'] [Abelian A'] [HasDerivedCategory.{wA'} A']
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  {B' : Type uB'} [Category.{vB'} B'] [Abelian B'] [HasDerivedCategory.{wB'} B']
  (F : A ⥤ B) [F.Additive] (F' : A' ⥤ B') [F'.Additive]
  [(F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  [(F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso A' (ComplexShape.up ℤ))]
  (E : A ⥤ A') [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (E' : B ⥤ B') [E'.Additive] [PreservesFiniteLimits E'] [PreservesFiniteColimits E']

/-- The total right derived functor of an additive functor out of an abelian category, on the
unbounded derived categories. -/
abbrev totalRightDerived (G : A ⥤ B) [G.Additive]
    [(G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    DerivedCategory A ⥤ DerivedCategory B :=
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

/-- The derived-functor unit `K(G) ⋙ Q_h ⟶ Q_h ⋙ RG`. -/
abbrev totalRightDerivedUnit (G : A ⥤ B) [G.Additive]
    [(G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ totalRightDerived G :=
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

end DCAG.Homology.DerivedSquare

end
