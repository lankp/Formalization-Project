/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSiteBaseChangeHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMateHorizontalPasting
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMatePasting
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PastingOfMates
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# The pasting law of square comparisons on objects

## Main results

* `DCAG.CategoryTheory.squareComparison_app_of_eq`: the pasting law
  `DCAG.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal` for square comparisons
  given as natural transformations that are equal to composites of three factors.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open DCAG.Cohomology.DerivedBaseChangePasting (transportNatTrans
  squareComparison_horizontal)

namespace DCAG.CategoryTheory

/-- `DCAG.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal` at an object, for square
comparisons given as natural transformations that are equal to composites of three factors. -/
theorem squareComparison_app_of_eq
    {X X' X'' Y Y' Y'' : Type*} [Category* X] [Category* X'] [Category* X'']
    [Category* Y] [Category* Y'] [Category* Y'']
    {H : X ⥤ X'} {H' : X' ⥤ X''} {Hc : X ⥤ X''}
    {F : X ⥤ Y} {F' : X' ⥤ Y'} {F'' : X'' ⥤ Y''}
    {G : Y ⥤ Y'} {G' : Y' ⥤ Y''} {Gc : Y ⥤ Y''}
    {P P₂ : X ⥤ Y'} {Q Q₂ : X' ⥤ Y''} {R R₂ : X ⥤ Y''}
    (nH : H ⋙ H' ≅ Hc) (nG : G ⋙ G' ≅ Gc)
    (a : H ⋙ F' ≅ P) (b : F ⋙ G ≅ P₂)
    (a' : H' ⋙ F'' ≅ Q) (b' : F' ⋙ G' ≅ Q₂)
    (a₀ : Hc ⋙ F'' ≅ R) (b₀ : F ⋙ Gc ≅ R₂)
    (esq : P = P₂) (esq' : Q = Q₂) (eouter : R = R₂)
    (α : H ⋙ F' ⟶ F ⋙ G) (α₂ : H' ⋙ F'' ⟶ F' ⋙ G') (α₀ : Hc ⋙ F'' ⟶ F ⋙ Gc)
    (hα : α = a.hom ≫ transportNatTrans esq ≫ b.inv)
    (hα₂ : α₂ = a'.hom ≫ transportNatTrans esq' ≫ b'.inv)
    (hα₀ : α₀ = a₀.hom ≫ transportNatTrans eouter ≫ b₀.inv)
    (M : X)
    (hsplit : F''.map (nH.inv.app M) ≫
        (a'.hom.app (H.obj M) ≫ (transportNatTrans esq').app (H.obj M) ≫
          b'.inv.app (H.obj M)) ≫
        G'.map (a.hom.app M ≫ (transportNatTrans esq).app M ≫ b.inv.app M) ≫
        nG.hom.app (F.obj M) =
      a₀.hom.app M ≫ (transportNatTrans eouter).app M ≫ b₀.inv.app M) :
    F''.map (nH.inv.app M) ≫ α₂.app (H.obj M) ≫ G'.map (α.app M) ≫
        nG.hom.app (F.obj M) =
      α₀.app M := by
  subst hα
  subst hα₂
  subst hα₀
  simpa only [NatTrans.comp_app] using hsplit

end DCAG.CategoryTheory
