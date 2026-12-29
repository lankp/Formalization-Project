/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedUnitComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedSquare

/-!
# Complexes computing a total right derived functor, and composition

For an additive functor `F` out of a Grothendieck abelian category, say that a complex `M`
*computes* `RF` when the derived-functor unit `F(M) ⟶ RF(M)` is an isomorphism (Leray's
acyclicity, for unbounded complexes). This file records three facts about that condition.

* It can be read on one K-injective resolution: for a quasi-isomorphism `q : M ⟶ N` with `N`
  K-injective, `M` computes `RF` exactly when `F(q)` is a quasi-isomorphism.
* An exact functor is computed by every complex.
* **Composition.** If `F₁` carries K-injective complexes to complexes computing `RF₂`, and `M`
  computes `RF₁` and `F₁(M)` computes `RF₂`, then `M` computes `R(F₁ ⋙ F₂)` — for any functor
  isomorphic to `F₁ ⋙ F₂`. This is the content of `R(F₂ ∘ F₁) = RF₂ ∘ RF₁` (Stacks 015M) used
  at a single complex, with no comparison isomorphism of derived functors to be built.

## Main results

* `DCAG.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_iff_of_quasiIso`
* `DCAG.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_of_exact`

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
-/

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

/-- **A complex computes `RF` exactly when `F` of one K-injective resolution of it is a
quasi-isomorphism.** -/
theorem isIso_totalRightDerivedUnit_app_iff_of_quasiIso (F : A ⥤ B) [F.Additive]
    [(F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    {M N : CochainComplex A ℤ} (q : M ⟶ N) (hq : QuasiIso q) [N.IsKInjective] :
    IsIso ((totalRightDerivedUnit F).app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M))
      ↔ IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q))) := by
  have hN : IsIso ((totalRightDerivedUnit F).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj N)) :=
    DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ _ _ N
  have hq' : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q)) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hq)
  have hR : IsIso ((DerivedCategory.Qh ⋙ totalRightDerived F).map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q)) := by
    rw [Functor.comp_map]
    infer_instance
  rw [← isIso_comp_right_iff _ ((DerivedCategory.Qh ⋙ totalRightDerived F).map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q)),
    ← (totalRightDerivedUnit F).naturality
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q),
    isIso_comp_right_iff]
  rfl

/-- **An exact functor is computed by every complex.** -/
theorem isIso_totalRightDerivedUnit_app_of_exact (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [(F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (M : CochainComplex A ℤ) :
    IsIso ((totalRightDerivedUnit F).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M)) := by
  obtain ⟨N, q, hN, hq⟩ := DCAG.Cohomology.Localization.enoughKInjectives M
  rw [isIso_totalRightDerivedUnit_app_iff_of_quasiIso F q hq]
  exact Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance))

end DCAG.Homology.DerivedSquare

end
