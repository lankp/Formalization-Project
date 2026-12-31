/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedTwistCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartsCover
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedFiniteTypeOnCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Cohomology of the module associated with a quasi-coherent module on a scheme

Let `U` be a scheme of the site and `F` a quasi-coherent module on `U`. The associated module `Fᵃ`
on the small étale site of the algebraic space `U` has zero cohomology in the positive degrees in
which `F` has. If `U` is locally Noetherian and `F` of finite type, then `Fᵃ` is coherent.

## Main results

* `AlgebraicGeometry.Space.nonempty_chartZariskiPushforward_idEtaleChart_iso`: the restriction of
  `Fᵃ` to the Zariski site of `U` is `F`.
* `AlgebraicGeometry.Space.isZero_rightDerived_evaluation_idEtaleChart_of_isZero_hgroup`: `H^q(U, F)
  = 0` implies `H^q(U, Fᵃ) = 0` for `q > 0`.
* `AlgebraicGeometry.Space.isCoherent_representedQuasicoherentSchemeEquivalence`: `Fᵃ` is coherent
  if `U` is locally Noetherian and `F` of finite type.
* `AlgebraicGeometry.Space.isZero_of_isQuasicoherentOnSite_of_subsingleton_terminal`: a
  quasi-coherent module without nonzero sections over a final affine étale chart is zero.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] enoughInjectives_modules

/-- The functor from the open subsets of a scheme `U` of the site to the étale charts of `U` is
continuous. -/
local instance isContinuous_chartComparisonFunctor_idEtaleChart (U : BigFppfOver B S hS) :
    (chartComparisonFunctor B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
      AlgebraicSpaces B S hS) (idEtaleChart B S hS U)).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme (idEtaleChart B S hS U)))
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  isContinuous_chartComparisonFunctor B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)
    (idEtaleChart B S hS U)

/-- The restriction to the Zariski site of the module associated with a quasi-coherent module `F` on
a scheme `U` is `F`. -/
theorem nonempty_chartZariskiPushforward_idEtaleChart_iso (U : BigFppfOver B S hS)
    (F : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hF : SheafOfModules.IsQuasicoherent F) :
    Nonempty ((SheafOfModules.pushforward.{u}
        (chartComparisonRingMap B S hS
          (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)
          (idEtaleChart B S hS U))).obj
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj ≅ F) := by
  have hunit := _root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⟨F, hF⟩
  exact ⟨(restrictToChartSchemeIsoChartComparison B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) _
      (idEtaleChart B S hS U)).symm ≪≫
    restrictToChartSchemeIdEtaleChartIso B S hS U _ ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mapIso
      ((representedSmallEtaleModuleEquivalence B S hS U).unitIso.app _).symm ≪≫
    (@asIso _ _ _ _ _ hunit).symm⟩

/-- Let `F` be a quasi-coherent module on a scheme `U` of the site and `q > 0`. If `H^q(U, F) = 0`,
then the `q`-th cohomology of the associated module is zero. -/
theorem isZero_rightDerived_evaluation_idEtaleChart_of_isZero_hgroup (U : BigFppfOver B S hS)
    (F : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hF : SheafOfModules.IsQuasicoherent F)
    (q : ℕ) (hq : 0 < q)
    (h : IsZero (Hgroup ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf ⊤ q F)) :
    IsZero (((SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O)) (op (idEtaleChart B S hS U))).rightDerived q).obj
      ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj) := by
  obtain ⟨e⟩ := nonempty_chartZariskiPushforward_idEtaleChart_iso B S hS U F hF
  exact isZero_rightDerived_evaluation_of_isZero_hgroup B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)
    (idEtaleChart B S hS U) _
    ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).property q hq
    (h.of_iso ((Hfunctor ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf ⊤ q).mapIso e))

/-- Let `F` be a quasi-coherent module on a scheme `U` of the site, `A` an étale chart of `U` and `q
> 0`. If the pullback of `F` to `A` has `H^q = 0`, then the `q`-th cohomology on `A` of the
associated module is zero. -/
theorem isZero_rightDerived_evaluation_etaleModulePullback_of_isZero_hgroup
    (U : BigFppfOver B S hS) (F : ((BigFppfOver.toScheme B S hS).obj U).Modules)
    (hF : SheafOfModules.IsQuasicoherent F)
    (A : SmallEtale B S hS (yoneda.obj U)) (q : ℕ) (hq : 0 < q)
    (h : IsZero (Hgroup (chartScheme A).ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback (chartSchemeMap ((isTerminalIdEtaleChart B S hS U).from A))).obj
        F))) :
    IsZero (((SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (chartSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
          AlgebraicSpaces B S hS) A).1
        (chartSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
          AlgebraicSpaces B S hS) A).2).O))
      (op (idEtaleChart B S hS (chartFppfObject B S hS
        (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)
          A)))).rightDerived
        q).obj
      ((etaleModulePullback B S hS
        (chartToSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
          AlgebraicSpaces B S hS) A)
        (isEtale_chartToSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
          AlgebraicSpaces B S hS) A)).obj
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj)) := by
  have hN := ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).property
  have hN' := isQuasicoherentOnSite_etaleModulePullback_chartToSpace B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) _ hN A
  obtain ⟨e₁⟩ := nonempty_chartZariskiPushforward_idEtaleChart_iso B S hS U F hF
  obtain ⟨e₂⟩ := nonempty_restrictToChartScheme_chartBaseChange B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) _ hN
    ((isTerminalIdEtaleChart B S hS U).from A)
  have i₁ := (restrictToChartSchemeIsoChartComparison B S hS
    (chartSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
      AlgebraicSpaces B S hS) A)
    ((etaleModulePullback B S hS
        (chartToSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
          AlgebraicSpaces B S hS) A)
        (isEtale_chartToSpace B S hS (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
          AlgebraicSpaces B S hS) A)).obj
        ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj)
    (idEtaleChart B S hS (chartFppfObject B S hS
      (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) A))).symm
  have i₂ := restrictToChartScheme_etaleModulePullback_idEtaleChart B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)
    ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj A
  have i₃ := (restrictToChartSchemeIsoChartComparison B S hS
    (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)
    ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj
    (idEtaleChart B S hS U)) ≪≫ e₁
  refine isZero_rightDerived_evaluation_of_isZero_hgroup B S hS _ _ _ hN' q hq
    (h.of_iso ((Hfunctor (chartScheme A).ringCatSheaf ⊤ q).mapIso
      (i₁ ≪≫ eqToIso i₂ ≪≫ e₂.symm ≪≫
        (Scheme.Modules.pullback (chartSchemeMap ((isTerminalIdEtaleChart B S hS U).from A))).mapIso
          i₃)))

/-- The module associated with a quasi-coherent module of finite type on a locally Noetherian scheme
is coherent. -/
theorem isCoherent_representedQuasicoherentSchemeEquivalence (U : BigFppfOver B S hS)
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (F : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hF : SheafOfModules.IsQuasicoherent F)
    (hft : SheafOfModules.IsFiniteType F) :
    IsCoherent B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).obj := by
  have : Fact (HasEtaleLocalProperty B S hS (yoneda.obj U)
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hasEtaleLocalProperty_of_representable B S hS _ _ U (Iso.refl _) inferInstance⟩
  exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS (yoneda.obj U)
    (isAlgebraicSpace_yoneda B S hS U) _).2
    ⟨((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨F, hF⟩).property,
      DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteTypeOnSite _
        (isFiniteTypeOnSite_representedQuasicoherentSchemeEquivalence B S hS U F hF hft)⟩

/-! ### Modules without global sections -/

/-- Let `X` have a final étale chart `W` with affine scheme. A quasi-coherent module on `X` without
nonzero sections over `W` is zero. -/
theorem isZero_of_isQuasicoherentOnSite_of_subsingleton_terminal (X : AlgebraicSpaces B S hS)
    {W : SmallEtale B S hS X.1} (hW : IsTerminal W) (hWa : IsAffineChart B S hS X.1 W)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (h : Subsingleton (M.val.obj (op W))) : IsZero M := by
  have haff : ∀ V : SmallEtale B S hS X.1, IsAffineChart B S hS X.1 V →
      Subsingleton (M.val.obj (op V)) := fun V hV ↦ by
    have hb := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 M hM W V hWa hV
      (hW.from V)
    let := chartAlgebra (hF := X.2) (hW.from V)
    let := chartSectionsModule M (hW.from V)
    exact (Equiv.ofBijective _ hb).symm.subsingleton
  refine isZero_of_subsingleton_val_obj B S hS X M (fun V ↦ ⟨fun x y ↦ ?_⟩)
  suffices hz : ∀ z : M.val.obj V, z = 0 by rw [hz x, hz y]
  intro z
  refine DCAG.SheafOfModules.eq_zero_of_locally_eq_zero z
    (generate_isAffineChart_mem_topology B S hS X V.unop) (fun Y g hg ↦ ?_)
  obtain ⟨Y', a, b, hb', rfl⟩ := hg
  have := haff Y' hb'
  have h1 : M.val.presheaf.map b.op z = 0 := @Subsingleton.elim _ this _ _
  have h2 : M.val.presheaf.map (a ≫ b).op z =
      M.val.presheaf.map a.op (M.val.presheaf.map b.op z) :=
    ConcreteCategory.congr_hom (M.val.presheaf.map_comp b.op a.op) z
  change M.val.presheaf.map (a ≫ b).op z = 0
  rw [h2, h1, map_zero]

end AlgebraicGeometry.Space

end
