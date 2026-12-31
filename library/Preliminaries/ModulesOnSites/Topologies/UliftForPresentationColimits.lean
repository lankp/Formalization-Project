/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/UliftForPresentationColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.SitesAndSheaves.SheafComposeColimits
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# The lift of sheaves of modules to a larger universe preserves colimits

## Main results

* `SheafOfModules.preservesColimitsOfShape_uliftForPresentationFunctor`: this statement.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' t m r v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The abelian sheaf of the lift of a sheaf of modules is the lift of its abelian sheaf. -/
public noncomputable def uliftForPresentationFunctorCompToSheafIso (R : Sheaf J RingCat.{r}) :
    (uliftForPresentationFunctor : SheafOfModules.{m} R ⥤ SheafOfModules.{max t m} R) ⋙
        toSheaf.{max t m} R ≅
      toSheaf.{m} R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{t, m} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by cat_disch)

section Colimits

variable (R : Sheaf J RingCat.{r})
  [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
  [HasWeakSheafify J AddCommGrpCat.{max t m}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}]

/-- The lift of sheaves of modules to a larger universe preserves colimits. -/
public theorem preservesColimitsOfShape_uliftForPresentationFunctor (K : Type w)
    [Category.{w'} K] [HasColimitsOfShape K (Cᵒᵖ ⥤ AddCommGrpCat.{m})]
    [HasColimitsOfShape K AddCommGrpCat.{m}] [HasColimitsOfShape K AddCommGrpCat.{max t m}]
    [HasColimitsOfShape K (SheafOfModules.{max t m} R)]
    [PreservesColimitsOfShape K (toSheaf.{m} R)]
    [PreservesColimitsOfShape K (toSheaf.{max t m} R)] :
    PreservesColimitsOfShape K
      (uliftForPresentationFunctor : SheafOfModules.{m} R ⥤ SheafOfModules.{max t m} R) := by
  have h₁ : PreservesColimitsOfShape K (sheafCompose J AddCommGrpCat.uliftFunctor.{t, m}) :=
    preservesColimitsOfShape_sheafCompose J AddCommGrpCat.uliftFunctor.{t, m} K
  have h₂ : PreservesColimitsOfShape K
      ((uliftForPresentationFunctor : SheafOfModules.{m} R ⥤ SheafOfModules.{max t m} R) ⋙
        toSheaf.{max t m} R) :=
    preservesColimitsOfShape_of_natIso
      (uliftForPresentationFunctorCompToSheafIso R :
        (uliftForPresentationFunctor : SheafOfModules.{m} R ⥤ SheafOfModules.{max t m} R) ⋙
          toSheaf.{max t m} R ≅ _).symm
  have : ReflectsColimitsOfShape K (toSheaf.{max t m} R) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (toSheaf.{max t m} R)

end Colimits

end SheafOfModules

end
