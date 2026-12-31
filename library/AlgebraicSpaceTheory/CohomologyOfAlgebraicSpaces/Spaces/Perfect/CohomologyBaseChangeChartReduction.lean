/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeChartReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.Categories.Adjunction.UnitSectionProjection
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangeUnderived
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompLaw
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ApproximationQcqsRestrict
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesId
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Conditions for cohomology and base change on an affine étale cover

## Main results

* `isPerfect_of_forall_isAffineChart_smallEtaleDerivedModulePullback`: perfectness of an object of
  `D(𝒪_Y)` is local on the affine étale charts of `Y`.
* `modulePullback_coefficient_conditions`: for a module, to be of finite presentation, flat and with
  proper support over the base is stable under base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 0A1P
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- An object of `D(𝒪_Y)` whose derived pullback to every affine étale chart of `Y` is perfect is
perfect. -/
theorem isPerfect_of_forall_isAffineChart_smallEtaleDerivedModulePullback
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (h : ∀ V : SmallEtale B S hS Y.1, IsAffineChart B S hS Y.1 V →
      RingedSite.IsPerfect (smallEtaleRingedSite B S hS (chartSpace B S hS Y V).1
        (chartSpace B S hS Y V).2)
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y V)).obj E)) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2) E := by
  refine isPerfect_of_forall_isPerfect_etaleRestrict B S hS
    (fun V : {V : SmallEtale B S hS Y.1 // IsAffineChart B S hS Y.1 V} ↦ chartSpace B S hS Y V.1)
    (fun V ↦ chartToSpace B S hS Y V.1) (fun V ↦ isEtale_chartToSpace B S hS Y V.1)
    (fun x ↦ ?_) E fun V ↦ isPerfect_of_iso B S hS (h V.1 V.2)
      ((smallEtaleDerivedModulePullbackIsoEtale B S hS _ _).app E)
  obtain ⟨i, y, hy⟩ := SmallEtale.exists_mem_range_of_coversTop B S hS Y.2
    (SmallEtale.coversTop_affineCharts B S hS Y.1) x
  exact ⟨i, y, hy⟩

section ModulePullback

variable {X' Y' : AlgebraicSpaces B S hS} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
  {g : Y' ⟶ Y}

/-- A module of finite presentation on an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_isFinitePresentation (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsFinitePresentation) : F.IsQuasicoherentOnSite :=
  have := hF
  DCAG.SheafOfModules.isQuasicoherentOnSite_of_quasicoherentData
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData F).choose

/-- A module of finite presentation is so over the ring sheaf of the small étale ringed topos. -/
private theorem isFinitePresentation_tensorRingSheaf (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsFinitePresentation) :
    SheafOfModules.IsFinitePresentation
      (show SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)) from F) :=
  hF

/-- A module of finite presentation on an algebraic space is of finite type on the site. -/
theorem isFiniteTypeOnSite_of_isFinitePresentation (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsFinitePresentation) : SheafOfModules.IsFiniteTypeOnSite F :=
  have h := SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation
    (S := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O) F
    (h := isFinitePresentation_tensorRingSheaf F hF)
  @SheafOfModules.isFiniteTypeOnSite_of_isFinitePresentationOnSite _ _ _ _ _ h

/-- Consider a cartesian square with `f : X ⟶ Y`, `f' : X' ⟶ Y'` and `g' : X' ⟶ X`.  If `F` on `X`
is of finite presentation, flat over `Y` and with support proper over `Y`, then `(g')^*F` is of
finite presentation, flat over `Y'` and with support proper over `Y'`. -/
theorem modulePullback_coefficient_conditions (sq : IsPullback g' f' f g)
    (hft : IsLocallyOfFiniteType B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hFfp : F.IsFinitePresentation) (hFflat : IsFlatOver B S hS X.2 f.hom F)
    (hFsupp : HasProperSupport B S hS X.2 Y.2 f.hom hft ((SheafOfModules.toSheaf _).obj F)) :
    ((modulePullback B S hS g').obj F).IsFinitePresentation ∧
      IsFlatOver B S hS X'.2 f'.hom ((modulePullback B S hS g').obj F) ∧
      HasProperSupport B S hS X'.2 Y'.2 f'.hom
        ((isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hft)
        ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g').obj F)) := by
  have hfin := isFiniteTypeOnSite_of_isFinitePresentation F hFfp
  have := isQuasicoherentOnSite_of_isFinitePresentation F hFfp
  have hqc' := isQuasicoherentOnSite_modulePullback_of_isFinitePresentation B S hS g' F hFfp
  have := isFinitePresentation_tensorRingSheaf F hFfp
  refine ⟨DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules
      (smallEtaleRingedToposModulesHom B S hS g') _,
    isFlatOver_modulePullback B S hS sq F hFflat,
    isClosed_supportOfSheaf_modulePullback B S hS g' F hfin, ?_⟩
  exact isProperOver_supportOfSheaf_modulePullback B S hS sq hft F hfin hFsupp.2

end ModulePullback

end AlgebraicGeometry.Space

end
