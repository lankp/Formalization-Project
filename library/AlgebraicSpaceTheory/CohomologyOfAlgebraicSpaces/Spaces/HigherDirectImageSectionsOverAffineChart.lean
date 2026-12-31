/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageSectionsOverAffineChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseHigherDirectImageAcyclic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.PushforwardInjectiveChartCohomology
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# The sections of a higher direct image over an affine chart

## References

* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The algebraic space of an affine chart is affine. -/
theorem isAffineSpace_chartBaseChangeTarget (V : SmallEtale B S hS Y.1)
    (hV : IsAffineChart B S hS Y.1 V) :
    IsAffineSpace B S hS (chartBaseChangeTarget B S hS V).1 :=
  isAffineSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.1).obj V) hV

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `F` quasi-coherent and `V` an affine chart
of `Y`. Then `H^q(V ×_Y X, F)` is isomorphic to the sections of `R^q f_* F` over `V`. -/
@[stacks 08EX]
def cohomologyAffineChartIsoSectionsHigherDirectImage (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V) (q : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
      (chartBaseChangeSpace B S hS f V).2
    have := enoughInjectives_modules B S hS (chartBaseChangeTarget B S hS V).1
      (chartBaseChangeTarget B S hS V).2
    ((modulePushforward B S hS (chartBaseChangeProjection B S hS f V) ⋙
            globalSectionsFunctor.{u + 1, u, u, u}
              ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
                (chartBaseChangeTarget B S hS V).1
                (chartBaseChangeTarget B S hS V).2).O))).rightDerived q).obj
        ((chartBaseChangeModulePullback B S hS f V).obj F) ≅
      (globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
            (chartBaseChangeTarget B S hS V).1
            (chartBaseChangeTarget B S hS V).2).O))).obj
        ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
            (isEtale_chartToSpace B S hS Y V)).obj
          (((modulePushforward B S hS f).rightDerived q).obj F)) :=
  haveI : ((chartBaseChangeModulePullback B S hS f V).obj F).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_etaleModulePullback B S hS (chartBaseChangeInclusion B S hS f V)
      (isEtale_chartBaseChangeInclusion B S hS f V) F hF
  cohomologyChartIsoSectionsHigherDirectImage B S hS f F V q
    (acyclicHigherDirectImages_of_isAffineSpace_of_affineTarget B S hS
      (chartBaseChangeProjection B S hS f V)
      (isAffineSpace_chartBaseChangeTarget B S hS V hV)
      (isQuasiCompact_chartBaseChangeProjection B S hS f V hfqc)
      (isQuasiSeparated_chartBaseChangeProjection B S hS f V hfqs)
      ((chartBaseChangeModulePullback B S hS f V).obj F))

end AlgebraicGeometry.Space
