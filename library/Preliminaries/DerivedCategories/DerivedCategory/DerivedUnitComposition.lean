/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedUnitComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedSquare

/-!
# Every complex computes the right derived functor of an exact functor

## Main results

* `DCAG.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_of_exact`: for an exact functor `F`
  out of a Grothendieck abelian category, the unit `F(M) ⟶ RF(M)` is an isomorphism for every
complex `M`.  -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteCohomologyPresheaf (totalRightDerivedCompUnit
  isRightDerivedFunctor_totalRightDerived_comp totalRightDerivedCompUnit_app)

universe wA wB wC vA vB vC uA uB uC wG wG'

namespace DCAG.Homology.DerivedSquare

variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- Every complex computes the right derived functor of an exact functor. -/
theorem isIso_totalRightDerivedUnit_app_of_exact (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [(F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (M : CochainComplex A ℤ) :
    IsIso ((totalRightDerivedUnit F).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M)) := by
  obtain ⟨N, q, hN, hq⟩ := DCAG.Cohomology.Localization.enoughKInjectives M
  rw [DCAG.Cohomology.Localization.isIso_derivedUnit_app_iff_of_quasiIso _ _ _ q]
  exact Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance))

end DCAG.Homology.DerivedSquare

end
