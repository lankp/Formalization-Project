/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeChartReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ApproximationQcqsRestrict
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSiteOfIsFinitePresentation

/-!
# Cohomology and base change: reduction to an affine base

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `E ∈ D(𝒪_X)` and `𝒢^•` a complex of
`𝒪_X`-modules. For an affine étale chart `V ⟶ Y` with base change `f_V : X_V ⟶ V`, the pullback
of `K = Rf_*(E ⊗^L 𝒢^•)` to `V` is `Rf_{V,*}(E|_{X_V} ⊗^L 𝒢^•|_{X_V})` (étale base change and
Stacks 07A4), and perfectness of `K` is local on the affine charts of `Y`. The hypotheses of
Stacks 0A1P on `f`, `E` and `𝒢^•` pass to `f_V`. This is the step "the question is local on
`Y`, hence we may assume `Y` affine" of the proof of Stacks 0A1P.

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_forall_isAffineChart_smallEtaleDerivedModulePullback`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Perfectness is local on the affine étale charts.** If the derived pullback of `E` to every
affine étale chart of `Y` is perfect, then `E` is perfect. -/
theorem isPerfect_of_forall_isAffineChart_smallEtaleDerivedModulePullback
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (h : ∀ V : SmallEtale B S hS Y.1, IsAffineChart B S hS Y.1 V →
      RingedSite.IsPerfect (smallEtaleRingedSite B S hS (chartSpace B S hS Y V).1
        (chartSpace B S hS Y V).2)
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y V)).obj E)) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2) E := by
  refine isPerfect_of_forall_isPerfect_etaleRestrict B S hS
    (fun V : {V : SmallEtale B S hS Y.1 // IsAffineChart B S hS Y.1 V} => chartSpace B S hS Y V.1)
    (fun V => chartToSpace B S hS Y V.1) (fun V => isEtale_chartToSpace B S hS Y V.1)
    (fun x => ?_) E fun V => isPerfect_of_iso B S hS (h V.1 V.2)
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

/-- A module of finite presentation, viewed as a module over the tensor ring sheaf of the small
étale ringed topos, is of finite presentation. -/
private theorem isFinitePresentation_tensorRingSheaf (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsFinitePresentation) :
    SheafOfModules.IsFinitePresentation
      (show SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)) from F) :=
  hF

/-- A module of finite presentation on an algebraic space is of finite type on the site. -/
theorem isFiniteTypeOnSite_of_isFinitePresentation (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsFinitePresentation) : SheafOfModules.IsFiniteTypeOnSite F :=
  have h := @DCAG.Sheaves.FinitePresentation.isFinitePresentationOnSite_of_isFinitePresentation
    (smallEtaleRingedTopos B S hS X) _ _ _ _ _ _ _ _ (isFinitePresentation_tensorRingSheaf F hF)
  @SheafOfModules.isFiniteTypeOnSite_of_isFinitePresentationOnSite _ _ _ _ _ h

/-- **The coefficient conditions of Stacks 0A1P are stable under base change.** In a cartesian
square, the pullback of a module of finite presentation, flat over `Y` and with support proper
over `Y`, is of finite presentation, flat over `Y'` and with support proper over `Y'`. -/
theorem modulePullback_coefficient_conditions (sq : IsPullback g' f' f g)
    (hft : IsLocallyOfFiniteType B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hFfp : F.IsFinitePresentation) (hFflat : IsFlatOver B S hS X.2 f.hom F)
    (hFsupp : HasProperSupport B S hS X.2 Y.2 f.hom hft ((SheafOfModules.toSheaf _).obj F)) :
    ((modulePullback B S hS g').obj F).IsFinitePresentation ∧
      IsFlatOver B S hS X'.2 f'.hom ((modulePullback B S hS g').obj F) ∧
      HasProperSupport B S hS X'.2 Y'.2 f'.hom
        ((isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hft)
        ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g').obj F)) := by
  have hqc := isQuasicoherentOnSite_of_isFinitePresentation F hFfp
  have hfin := isFiniteTypeOnSite_of_isFinitePresentation F hFfp
  have hqc' := isQuasicoherentOnSite_modulePullback_of_isFinitePresentation B S hS g' F hFfp
  have := isFinitePresentation_tensorRingSheaf F hFfp
  refine ⟨DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules
      (smallEtaleRingedToposModulesHom B S hS g') _,
    isFlatOver_modulePullback B S hS sq F hFflat,
    isClosed_supportOfSheaf_modulePullback B S hS g' F hfin, ?_⟩
  exact isProperOver_supportOfSheaf_modulePullback B S hS sq hft F hqc hfin hFsupp.2

end ModulePullback

end AlgebraicGeometry.Space

end
