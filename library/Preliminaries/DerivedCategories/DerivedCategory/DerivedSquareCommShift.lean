/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedSquareCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedSquare
public import Preliminaries.DerivedCategories.HomotopyCategory.InducedCommShift
public import Preliminaries.DerivedCategories.ConnectingMorphismNatTrans
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules

/-!
# The derived transformation of a square is compatible with the shift

For a natural transformation `c : F ⋙ E' ⟶ E ⋙ F'` with `E`, `E'` exact, the derived
transformation `DCAG.Homology.DerivedSquare.derivedSquare c :
RF ⋙ E'.mapDerivedCategory ⟶ E.mapDerivedCategory ⋙ RF'` commutes with the shift, for the
canonical commutation of the two composite functors with the shift. It is the descent, along the
right derived functor `RF ⋙ E'.mapDerivedCategory` whose unit commutes with the shift, of a
transformation commuting with the shift, and such a descent inherits the compatibility
(`DCAG.Triangulated.natTransCommShift_rightDerivedDesc`).

This is what the passage from sheaves to bounded below complexes
(`CategoryTheory.NatTrans.isIso_app_of_isGE`) and dimension shifting
(`DCAG.Triangulated.isIso_app_of_dimensionShifting`) ask of a base change map.

## Main results

* `DCAG.Homology.DerivedSquare.totalRightDerived_isTriangulated`: the total right derived
  functor of an additive functor out of a Grothendieck abelian category is triangulated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteCohomologyPresheaf (totalRightDerivedCompUnit
  isRightDerivedFunctor_totalRightDerived_comp)

universe wA wA' wB wB' vA vA' vB vB' uA uA' uB uB' wG

namespace DCAG.Homology.DerivedSquare

variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wA} A]
  {A' : Type uA'} [Category.{vA'} A'] [Abelian A'] [HasDerivedCategory.{wA'} A']
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  {B' : Type uB'} [Category.{vB'} B'] [Abelian B'] [HasDerivedCategory.{wB'} B']
  {F : A ⥤ B} [F.Additive] {F' : A' ⥤ B'} [F'.Additive]
  [(F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  [(F'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso A' (ComplexShape.up ℤ))]
  {E : A ⥤ A'} [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  {E' : B ⥤ B'} [E'.Additive] [PreservesFiniteLimits E'] [PreservesFiniteColimits E']

omit [HasDerivedCategory.{wA'} A'] [HasDerivedCategory.{wB'} B'] in
/-- **The total right derived functor is triangulated**, for its canonical commutation with the
shift: it is a right derived functor of the triangulated functor `K(G) ⋙ Q_h`, and every complex
of a Grothendieck abelian category has a K-injective resolution. -/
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
