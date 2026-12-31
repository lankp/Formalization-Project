/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseHigherDirectImageAcyclic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageVanishingOnCoveringChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.PushforwardInjectiveChartCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# Higher direct images over an affine algebraic space

A quasi-coherent module on an affine algebraic space is determined by its global sections, and the
global sections of `R^q f_*F` over an affine base are `H^q(X, F)`.

## Main results

* `AlgebraicGeometry.Space.isIso_of_bijective_app_of_isTerminal`: a morphism of quasi-coherent
  modules on an affine algebraic space is an isomorphism if it is bijective on global sections.
* `AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_of_isZero_globalSectionsAb`:
  `R^q f_*F = 0` if `H^q(X, F) = 0`.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Quasi-coherent modules on an affine algebraic space are determined by their global sections.**
Let `V` be an affine étale chart of `Y` that is terminal in the small étale site.  A morphism of
quasi-coherent `𝒪_Y`-modules that is bijective on the sections over `V` is an isomorphism. -/
theorem isIso_of_bijective_app_of_isTerminal {Y : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS Y.1 Y.2} (φ : M ⟶ N) (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) {V : SmallEtale B S hS Y.1} (hV : IsTerminal V)
    (hVa : IsAffineChart B S hS Y.1 V) (h : Function.Bijective (φ.val.app (op V)).hom) :
    IsIso φ := by
  refine SmallEtale.isIso_of_bijective_app_of_isAffineChart B S hS Y.1 Y.2 φ fun Z hZ ↦ ?_
  let f := hV.from Z
  let _ := chartAlgebra (hF := Y.2) f
  have hcM := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 M hM
    V Z hVa hZ f
  have hcN := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 N hN
    V Z hVa hZ f
  have ht : Function.Bijective (LinearMap.lTensor (chartRing B S hS Y.1 Y.2 Z)
      (φ.val.app (op V)).hom) :=
    ((LinearEquiv.ofBijective _ h).lTensor (chartRing B S hS Y.1 Y.2 Z)).bijective
  refine (Function.Bijective.of_comp_iff _ hcM).1 ?_
  convert hcN.comp ht using 1
  exact funext fun z ↦ app_sectionsBaseChange φ f z

variable (B S hS) in
/-- **Higher direct images over an affine base**, [Stacks, Tags 01XJ and 01XK] for algebraic spaces:
let `f : X ⟶ Y` be quasi-compact and quasi-separated with `Y` affine, and `F` a quasi-coherent
`𝒪_X`-module.  If `H^q(X, F) = 0`, then `R^q f_*F = 0`: the module `R^q f_*F` is quasi-coherent
(AxiomMath's `isQuasicoherentOnSite_rightDerived_modulePushforward'`, Tag 0720), and its global
sections are `H^q(X, F)` (AxiomMath's `globalSectionsRightDerivedIsoOfIsAffineSpace`, the case of an
affine base in Tag 08EX). -/
theorem isZero_rightDerived_modulePushforward_of_isZero_globalSectionsAb
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hY : IsAffineSpace B S hS Y.1)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (q : ℕ)
    (h : IsZero (((globalSectionsAb B S hS X).rightDerived q).obj F)) :
    IsZero (((modulePushforward B S hS f).rightDerived q).obj F) := by
  have := hF
  have := enoughInjectives_modules B S hS Y.1 Y.2
  have := modulePushforward_additive B S hS f
  refine isZero_of_isAffineSpace_of_isZero_globalSections B S hS Y hY _
    (isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS f hfqc hfqs F q) ?_
  refine IsZero.of_iso ?_ (globalSectionsRightDerivedIsoOfIsAffineSpace B S hS f hY hfqc hfqs F
    q).symm
  let G := modulePushforward B S hS f ⋙
    DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
  have h1 : IsZero (((G ⋙ forget₂ _ AddCommGrpCat.{u + 1}).rightDerived q).obj F) :=
    h.of_iso ((Functor.rightDerivedIsoOfNatIso (globalSectionsModulePushforwardIso B S hS f)
      q).app F)
  exact _root_.isZero_of_faithful (forget₂ _ AddCommGrpCat.{u + 1})
    (h1.of_iso ((Functor.rightDerivedCompIso G (forget₂ _ AddCommGrpCat.{u + 1}) q).app F).symm)

end AlgebraicGeometry.Space
