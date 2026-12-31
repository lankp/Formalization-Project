/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBaseHigherDirectImageAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Higher direct images over an affine base


## References

* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- If `Y` is affine and the `R^q f_* F` are quasi-coherent, then they are acyclic for global
sections. -/
theorem acyclicHigherDirectImages_of_isAffineSpace (f : X ⟶ Y)
    (hY : IsAffineSpace B S hS Y.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hqc : ∀ q : ℕ,
      have := hasInjectiveResolutions_modules B S hS X.1 X.2
      (((modulePushforward B S hS f).rightDerived q).obj F).IsQuasicoherentOnSite) :
    AcyclicHigherDirectImages B S hS f F :=
  fun q _ hp ↦
    isZero_rightDerived_globalSections_of_isAffineSpace B S hS Y hY _ (hqc q) _ hp

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated and `Y` affine. The higher direct images of
a quasi-coherent module are acyclic for global sections. -/
theorem acyclicHigherDirectImages_of_isAffineSpace_of_affineTarget (f : X ⟶ Y)
    (hY : IsAffineSpace B S hS Y.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    [F.IsQuasicoherentOnSite] :
    AcyclicHigherDirectImages B S hS f F :=
  acyclicHigherDirectImages_of_isAffineSpace B S hS f hY F fun q ↦
    isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS f hfqc hfqs F q

/-- For a quasi-compact and quasi-separated `f : X ⟶ Y` with `Y` affine and a quasi-coherent `F`,
the derived functors of `Γ(Y, f_* -)` at `F` are the modules `Γ(Y, R^n f_* F)`. -/
def globalSectionsRightDerivedIsoOfIsAffineSpace (f : X ⟶ Y)
    (hY : IsAffineSpace B S hS Y.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    [F.IsQuasicoherentOnSite] (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    ((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived n).obj F ≅
      (globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj
        (((modulePushforward B S hS f).rightDerived n).obj F) :=
  globalSectionsRightDerivedIso B S hS f F
    (acyclicHigherDirectImages_of_isAffineSpace_of_affineTarget B S hS f hY hfqc hfqs F) n

end AlgebraicGeometry.Space
