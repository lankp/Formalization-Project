/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPullbackPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ChartLocalPerfectness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.PropertiesOfSchemes.FreeSections

/-!
# The derived pullback of a perfect object of an algebraic space is perfect

## Main results

* `AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback`
* `AlgebraicGeometry.Space.isPerfect_unit`: the structure sheaf is perfect.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08H6](https://stacks.math.columbia.edu/tag/08H6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces.  If `E` in `D(𝒪_Y)` is perfect, then so is
`Lf^*E`. -/
theorem isPerfect_smallEtaleDerivedModulePullback (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2) E) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleDerivedModulePullback B S hS f).obj E) := by
  refine isPerfect_of_hasStrictlyPerfectModel_chart _ fun U ↦ ?_
  let R : Presieve U := fun V _ ↦ ∃ (W : SmallEtale B S hS Y.1) (q : V.1.left ⟶ W.1.left),
    yoneda.map q ≫ W.1.hom = V.1.hom ≫ f.hom ∧
      HasStrictlyPerfectModel B S hS
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y W)).obj E)
  refine ⟨R, ?_, fun V g ⟨W, q, hq, hW⟩ ↦ ?_⟩
  · rw [SmallEtale.mem_topology_iff_exists_mem_range]
    intro z
    obtain ⟨A₀, a₀, ha₀S, ha₀E⟩ := Y.2.exists_atlas
    let W₀ : SmallEtale B S hS Y.1 := ⟨CostructuredArrow.mk a₀, ha₀E⟩
    obtain ⟨V₁, π₁, q₁, hq₁, z₁, hz₁⟩ := exists_chart_over B S hS f U W₀ ha₀S z
    obtain ⟨R₀, hR₀, hR₀mod⟩ := exists_hasStrictlyPerfectModel_chart_of_isPerfect E hE W₀
    obtain ⟨W', m, ⟨W'', m', m'', hm'', rfl⟩, w, hw⟩ :=
      (SmallEtale.mem_topology_iff_exists_mem_range B S hS Y.1 _).1 hR₀
        (((BigFppfOver.toScheme B S hS).map q₁) z₁)
    obtain ⟨T', π, p', hp', -, w', hw'₁, -⟩ :=
      exists_chart_pullback B S hS f V₁ q₁ hq₁ (m' ≫ m'') z₁ w hw.symm
    refine ⟨T', π ≫ π₁, Sieve.le_generate R _ _ (show R (π ≫ π₁) from ⟨W', p', hp',
      (hR₀mod m'' hm'').chartRestriction m'⟩), w', ?_⟩
    rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hw'₁, hz₁]
  · exact (hW.smallEtaleDerivedModulePullback_obj (chartSpaceMapOver B S hS q)).of_iso
      ((smallEtaleDerivedModulePullbackCompIso B S hS (chartSpaceMapOver B S hS q)
          (chartToSpace B S hS Y W)).app E ≪≫
        (smallEtaleDerivedModulePullbackCongr B S hS
          (chartSpaceMapOver_comp_chartToSpace B S hS f q hq)).app E ≪≫
        ((smallEtaleDerivedModulePullbackCompIso B S hS (chartToSpace B S hS X V) f).app E).symm)

/-- The structure sheaf of an algebraic space, placed in degree zero, is a perfect object of
`D(𝒪_X)`. -/
theorem isPerfect_unit (X : AlgebraicSpaces B S hS) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2)
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) 0).obj
        (SheafOfModules.unit _)) := by
  refine isPerfect_of_hasStrictlyPerfectModel_chart _ fun U ↦ ⟨fun _ _ ↦ True, ?_,
    fun V g _ ↦ ?_⟩
  · have : Sieve.generate (fun _ _ ↦ True : Presieve U) = ⊤ := by
      rw [eq_top_iff]
      intro W f _
      exact ⟨W, 𝟙 W, f, trivial, Category.id_comp f⟩
    rw [this]
    exact (SmallEtale.topology B S hS X.1).top_mem U
  · let Y := chartSpace B S hS X V
    refine ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y)), fun j ↦ ?_,
      ⟨0, 0, inferInstance, inferInstance⟩,
      ⟨smallEtaleDerivedModulePullbackUnitIso (chartToSpace B S hS X V) ≪≫
        (DerivedCategory.singleFunctorIsoCompQ _ 0).app _⟩⟩
    by_cases hj : j = 0
    · subst hj
      exact (isRetractOfFiniteFree_self _).of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm
    · exact ⟨0, 0, 0, (HomologicalComplex.isZero_single_obj_X _ 0 _ j hj).eq_of_src _ _⟩

end AlgebraicGeometry.Space
