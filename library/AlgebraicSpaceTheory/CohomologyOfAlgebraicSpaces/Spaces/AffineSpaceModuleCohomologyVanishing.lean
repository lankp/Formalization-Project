/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSpaceModuleCohomologyVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsTerminalChart
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsTerminalObject
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Cohomology of quasi-coherent modules on an affine algebraic space

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If `V` is a terminal chart of `X`, the derived functors of global sections are those of the
sections over `V`. -/
def rightDerivedGlobalSectionsIsoEvaluationChart (X : AlgebraicSpaces B S hS)
    {V : SmallEtale B S hS X.1} (hV : IsTerminal V) (p : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived p ≅
      (SheafOfModules.evaluation
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) (op V)).rightDerived p ⋙
        ModuleCat.restrictScalars (globalSectionEval
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) (op V)) ⋙
        ModuleCat.uliftFunctor.{u + 1} _) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  Functor.rightDerivedIsoOfNatIso
    (globalSectionsIsoEvaluation
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) hV) p ≪≫
  Functor.rightDerivedCompIso
    (SheafOfModules.evaluation
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) (op V))
    (ModuleCat.restrictScalars (globalSectionEval
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) (op V)) ⋙
      ModuleCat.uliftFunctor.{u + 1} _) p

/-- If `V` is a terminal chart of `X`, then `H^p(X, M)` is zero if the derived sections over `V`
are. -/
theorem isZero_rightDerived_globalSections_of_isTerminalChart (X : AlgebraicSpaces B S hS)
    {V : SmallEtale B S hS X.1} (hV : IsTerminal V) (M : Modules.{u, u} B S hS X.1 X.2) (p : ℕ)
    (h : have := hasInjectiveResolutions_modules B S hS X.1 X.2
      IsZero (((SheafOfModules.evaluation
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
        (op V)).rightDerived p).obj M)) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived p).obj M) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  refine IsZero.of_iso ?_
    ((rightDerivedGlobalSectionsIsoEvaluationChart B S hS X hV p).app M)
  exact (ModuleCat.restrictScalars (globalSectionEval
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) (op V)) ⋙
    ModuleCat.uliftFunctor.{u + 1} _).map_isZero h

/-- If `X` is affine and `M` quasi-coherent, then `H^p(X, M) = 0` for `p > 0`. -/
theorem isZero_rightDerived_globalSections_of_isAffineSpace (X : AlgebraicSpaces B S hS)
    (hX : IsAffineSpace B S hS X.1) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (p : ℕ) (hp : 0 < p) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived p).obj M) := by
  obtain ⟨V, ⟨hV⟩, hVaff⟩ := exists_isTerminal_isAffine_chart B S hS X hX
  exact isZero_rightDerived_globalSections_of_isTerminalChart B S hS X hV M p
    (isZero_rightDerived_evaluation_of_isAffineChart B S hS X.1 X.2 M hM V hVaff p hp)

end AlgebraicGeometry.Space
