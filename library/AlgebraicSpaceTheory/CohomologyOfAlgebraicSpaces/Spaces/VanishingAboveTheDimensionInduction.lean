/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/VanishingAboveTheDimensionInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyNaturality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AlternatingCech.HigherVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealSheafSmulTop
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardGlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedTwistCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Dimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeDimensionDenseOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZariskiMainTheoremGeneral
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import Preliminaries.Categories.Abelian.PointwiseBiproductFunctor
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.DerivedCategories.DerivedFunctorLongExactVanishing
public import Preliminaries.DerivedCategories.WeakSerreRightDerivedOfAcyclicComplex
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.GlobalSheafCohomology
public import SchemeTheory.CohomologyOfSchemes.SchemeOpenRestriction.Basic
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisRightDerived
import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive

/-!
# Vanishing of cohomology above the dimension

Let `X` be a quasi-compact and quasi-separated algebraic space with `dim X ≤ d`. Then `Hᑫ(X, F) = 0`
for every quasi-coherent `𝒪_X`-module `F` and every `q > d`. The proof is by induction along
elementary distinguished squares.

## References

* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 0A4R](https://stacks.math.columbia.edu/tag/0A4R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry

/-! ### Quasi-compact open subsets of an affine scheme -/

section Zariski

/-- Let `X` be an affine scheme with `dim X ≤ d`, `U` a quasi-compact open subset and `F` a
quasi-coherent module. Then `Hᑫ(U, F) = 0` for `q ≥ d`, `q > 0`. -/
theorem isZero_hgroup_of_isAffine_of_topologicalKrullDim_le
    (X : Scheme.{u}) [IsAffine X] (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens)
    (hU : IsCompact (U : Set X)) (d q : ℕ) (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (hdq : d ≤ q) (hq : 0 < q) :
    IsZero (Hgroup X.ringCatSheaf U q F) := by
  have : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    DCAG.Topology.hasExt_sheafOpens X
  have : SpectralSpace X := spectralSpace_of_compactSpace_of_quasiSeparatedSpace X
  rw [DCAG.Cohomology.AffineCover.isZero_hgroup_iff_isZero_cohomologyPresheaf]
  have h0 := (DCAG.Cohomology.AffineCover.isZero_hgroup_iff_isZero_cohomologyPresheaf ⊤ F
    q).1 (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffine (X := X) F q hq)
  have : Epi ((((SheafOfModules.toSheaf X.ringCatSheaf).obj F).cohomologyPresheaf q).map
      (homOfLE (show U ≤ ⊤ from le_top)).op) :=
    (AddCommGrpCat.epi_iff_surjective _).2 <|
      DCAG.CohomologyVanishing.surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) q
        (hdim.trans (by exact_mod_cast hdq)) U hU
  exact IsZero.of_epi ((((SheafOfModules.toSheaf X.ringCatSheaf).obj F).cohomologyPresheaf q).map
    (homOfLE (show U ≤ ⊤ from le_top)).op) h0

/-- Let `Y ⟶ X` be an open immersion of a quasi-compact scheme into an affine scheme with `dim X ≤
d`, and `F` a quasi-coherent `𝒪_Y`-module. Then `Hᑫ(Y, F) = 0` for `q ≥ d`, `q > 0`. -/
theorem isZero_hgroup_of_isOpenImmersion_of_isAffine
    {Y X : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.IsOpenImmersion g] [IsAffine X]
    [CompactSpace Y] (F : Y.Modules) [F.IsQuasicoherent] (d q : ℕ)
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (hdq : d ≤ q) (hq : 0 < q) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ q F) := by
  let W := g.opensRange
  let φ : Y ≅ W.toScheme := g.isoOpensRange
  have hW : IsCompact (W : Set X) := by
    simpa [W] using isCompact_range g.continuous
  have hz : IsZero (Hgroup X.ringCatSheaf W q ((Scheme.Modules.pushforward g).obj F)) :=
    isZero_hgroup_of_isAffine_of_topologicalKrullDim_le X _ W hW d q hdim hdq hq
  have e0 : (Scheme.Modules.pushforward g).obj F ≅
      (Scheme.Modules.pushforward W.ι).obj ((Scheme.Modules.pushforward φ.hom).obj F) :=
    (Scheme.Modules.pushforwardCongr (Scheme.Hom.isoOpensRange_hom_ι g).symm).app F ≪≫
      (Scheme.Modules.pushforwardComp φ.hom W.ι).app F
  have e1 : (Scheme.Modules.restrictFunctor W.ι).obj ((Scheme.Modules.pushforward g).obj F) ≅
      (Scheme.Modules.pushforward φ.hom).obj F :=
    (Scheme.Modules.restrictFunctor W.ι).mapIso e0 ≪≫
      (Scheme.Modules.restrictFunctorAdjCounitIso W.ι).app _
  have h3 : IsZero (Hgroup W.toScheme.ringCatSheaf ⊤ q
      ((Scheme.Modules.restrictFunctor W.ι).obj ((Scheme.Modules.pushforward g).obj F))) :=
    hz.of_iso ((DCAG.Cohomology.SchemeOpenRestriction.hfunctorRestrictNatIso X W q).app
      ((Scheme.Modules.pushforward g).obj F)).symm
  have h4 : IsZero (Hgroup W.toScheme.ringCatSheaf ⊤ q
      ((Scheme.Modules.pushforward φ.hom).obj F)) :=
    h3.of_iso ((Hfunctor W.toScheme.ringCatSheaf ⊤ q).mapIso e1.symm)
  exact (DCAG.Cohomology.ClosedImmersion.hgroupPushforwardIso φ.hom F q).isZero_iff.2 h4

end Zariski

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cohomology on a represented algebraic space -/

/-- If `Hⁿ(T, 𝓕) = 0` for every quasi-coherent module `𝓕` on the scheme `T`, with `n > 0`, then `Hⁿ`
of every quasi-coherent module on the algebraic space of `T` is zero. -/
theorem isZero_rightDerived_globalSectionsFunctor_schemeSpace_of_isZero_hgroup
    (T : BigFppfOver B S hS) (M : Modules.{u, u} B S hS (schemeSpace T).1 (schemeSpace T).2)
    (hM : M.IsQuasicoherentOnSite) (n : ℕ) (hn : 0 < n)
    (h : ∀ F : ((BigFppfOver.toScheme B S hS).obj T).Modules, SheafOfModules.IsQuasicoherent F →
      IsZero (Hgroup ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf ⊤ n F)) :
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS (schemeSpace T).1 (schemeSpace T).2).O)).rightDerived n).obj
        M) := by
  let O := DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS (schemeSpace T).1 (schemeSpace T).2).O
  let X : (SmallEtale B S hS (schemeSpace T).1)ᵒᵖ := Opposite.op (idEtaleChart B S hS T)
  have hX : IsInitial X := (isTerminalIdEtaleChart B S hS T).op
  let e := globalSectionsFunctorForgetIsoEvaluation.{u + 1, u, u, u} O X hX
  have : (SheafOfModules.evaluation O X).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let E := representedQuasicoherentSchemeEquivalence B S hS T
  let F := E.inverse.obj ⟨M, hM⟩
  have hM' : ((E.functor.obj F).obj) ≅ M :=
    (ObjectProperty.ι _).mapIso (E.counitIso.app ⟨M, hM⟩)
  have h0 : IsZero (((SheafOfModules.evaluation O X).rightDerived n).obj M) :=
    (isZero_rightDerived_evaluation_idEtaleChart_of_isZero_hgroup B S hS T F.obj F.property n hn
      (h F.obj F.property)).of_iso
        (((SheafOfModules.evaluation O X).rightDerived n).mapIso hM').symm
  have h1 : IsZero ((forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1}).obj
      (((globalSectionsFunctor.{u + 1, u, u, u} O).rightDerived n).obj M)) :=
    IsZero.of_iso (Functor.map_isZero (forget₂ (ModuleCat.{u} (O.obj.obj X)) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}) h0)
      (((Functor.rightDerivedCompIso (globalSectionsFunctor.{u + 1, u, u, u} O)
          (forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1}) n).app
            M).symm ≪≫
        (ModuleSheafCohomology.rightDerivedIso e n).app M ≪≫
          (Functor.rightDerivedCompIso (SheafOfModules.evaluation O X)
            (forget₂ (ModuleCat.{u} (O.obj.obj X)) AddCommGrpCat.{u} ⋙
              AddCommGrpCat.uliftFunctor.{u + 1, u}) n).app M)
  exact ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.isZero_iff_subsingleton.1 h1)

/-- If `X ⟶ Y` is étale, then `dim X ≤ dim Y`. -/
theorem dimension_le_of_isEtale {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsEtale B S hS f) : dimension B S hS X hX ≤ dimension B S hS Y hY :=
  iSup_le fun x ↦ (dimensionAtPoint_eq_of_isEtale B S hS hX hY f hf x).trans_le
    (le_iSup (dimensionAtPoint B S hS Y hY) _)

/-- The cohomology of a module is zero as a group if and only if it is zero as a module over the
global functions. -/
theorem isZero_rightDerived_globalSectionsAb_iff (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) (q : ℕ) :
    IsZero (((globalSectionsAb B S hS X).rightDerived q).obj F) ↔
      IsZero (((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived q).obj F) := by
  let O := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O
  let e := (Functor.rightDerivedCompIso (globalSectionsFunctor.{u + 1, u, u, u} O)
    (forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1}) q).app F
  exact ⟨fun h ↦ _root_.isZero_of_faithful (forget₂ _ AddCommGrpCat.{u + 1}) (h.of_iso e.symm),
    fun h ↦ (Functor.map_isZero (forget₂ _ AddCommGrpCat.{u + 1}) h).of_iso e⟩

/-- Let `P ⟶ V` be an open immersion of a quasi-compact algebraic space into an affine one with `dim
V ≤ d`, and `N` a quasi-coherent `𝒪_P`-module. Then `Hᑫ(P, N) = 0` for `q ≥ d`, `q > 0`. -/
theorem isZero_rightDerived_globalSectionsAb_of_isOpenImmersion_of_isAffineSpace
    {V P : AlgebraicSpaces B S hS} (i : P ⟶ V) (hi : IsOpenImmersion B S hS i.hom)
    (hV : IsAffineSpace B S hS V.1) (d q : ℕ) (hdim : dimension B S hS V.1 V.2 ≤ d)
    (hdq : d ≤ q) (hq : 0 < q) (hP : IsQuasiCompactSpace B S hS P.1)
    (N : Modules.{u, u} B S hS P.1 P.2) (hN : N.IsQuasicoherentOnSite) :
    IsZero (((globalSectionsAb B S hS P).rightDerived q).obj N) := by
  obtain ⟨T, hT, ⟨eV⟩⟩ := hV
  have hi' : IsOpenImmersion B S hS (i.hom ≫ eV.hom) :=
    isOpenImmersion_comp B S hS _ _ hi (isOpenImmersion_of_isIso B S hS eV.hom)
  let T' := hi'.rep.pullback (𝟙 (yoneda.obj T))
  let g : T' ⟶ T := hi'.rep.snd (𝟙 (yoneda.obj T))
  have hg : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map g) :=
    hi'.property_snd (𝟙 (yoneda.obj T))
  have : IsIso (hi'.rep.fst (𝟙 (yoneda.obj T))) :=
    (hi'.rep.isPullback (𝟙 (yoneda.obj T))).isIso_fst_of_isIso
  let e : yoneda.obj T' ≅ P.1 := asIso (hi'.rep.fst (𝟙 (yoneda.obj T)))
  have hT'c : CompactSpace ((BigFppfOver.toScheme B S hS).obj T') :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      (IsQuasiCompactSpace.of_iso B S hS hP e.symm)
  have hdimT : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj T) ≤ (d : WithBot ℕ∞) := by
    rw [← dimension_yoneda_eq_topologicalKrullDim B S hS T]
    exact (dimension_le_of_isEtale B S hS (isAlgebraicSpace_yoneda B S hS T) V.2 eV.inv
      (isEtale_of_isIso B S hS _)).trans hdim
  let f : P ⟶ schemeSpace T' := ObjectProperty.homMk e.inv
  have haff : IsAffineHom B S hS f.hom := isAffineHom_of_isIso (f := e.inv)
  have hz := isZero_rightDerived_globalSectionsFunctor_schemeSpace_of_isZero_hgroup B S hS T'
    ((modulePushforward B S hS f).obj N)
    (isQuasicoherentOnSite_modulePushforward_of_isAffineHom _ _ _ f haff _ hN) q hq
    (fun G _ ↦ isZero_hgroup_of_isOpenImmersion_of_isAffine
      ((BigFppfOver.toScheme B S hS).map g) G d q hdimT hdq hq)
  rw [isZero_rightDerived_globalSectionsAb_iff]
  exact _root_.isZero_of_faithful (forget₂ _ AddCommGrpCat.{u + 1})
    ((Functor.map_isZero (forget₂ _ AddCommGrpCat.{u + 1}) hz).of_iso
      (cohomologyIsoOfIsAffineHom B S hS f haff N hN q))

/-- A quasi-compact open subspace of a quasi-compact and quasi-separated algebraic space of
dimension at most `0` is closed. -/
theorem isClosed_range_pointsMap_ι_of_dimension_le_zero {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (hWqc : IsQuasiCompactSpace B S hS W)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W)
    (hdim : dimension B S hS W hW ≤ 0) (U : Subfunctor W) (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) :
    IsClosed (Set.range (pointsMap B S hS U.toFunctor U.ι)) := by
  have : SpectralSpace (points B S hS W) :=
    spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated B S hS W hW hWqc hWqs
  have hk : topologicalKrullDim (points B S hS W) ≤ 0 :=
    (topologicalKrullDim_points_eq_dimension_of_isDecentSpace B S hS hW
      (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS W hW hWqs)).trans_le hdim
  have : CompactSpace (points B S hS U.toFunctor) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS hU.1 hUqc
  have hc : IsCompact (Set.range (pointsMap B S hS U.toFunctor U.ι)) :=
    isCompact_range (continuous_pointsMap B S hS U.ι)
  rcases isEmpty_or_nonempty (points B S hS W) with h | h
  · simp [Set.eq_empty_of_isEmpty]
  · have h0 : topologicalKrullDim (points B S hS W) = 0 :=
      le_antisymm hk (by
        obtain ⟨x⟩ := h
        have : Nonempty (TopologicalSpace.IrreducibleCloseds (points B S hS W)) :=
          ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
        exact Order.krullDim_nonneg)
    have := ((isProfiniteStacks_iff_compact_t2_totallyDisconnected _).1
      (DCAG.CohomologyVanishing.isProfiniteStacks_of_topologicalKrullDim_eq_zero h0)).2.1
    exact hc.isClosed

/-- An open subspace `U` of `W` and an open immersion `g : V ⟶ W` whose image contains the
complement of `U` form an elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_of_compl_subset {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (hU : IsOpenSubspace B S hS U)
    (hV : IsAlgebraicSpace B S hS V) (g : V ⟶ W) (hg : IsOpenImmersion B S hS g)
    (h : (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ ⊆
      Set.range (pointsMap B S hS V g)) :
    IsElementaryDistinguishedSquare B S hS hW U g := by
  have _ : Mono g := mono_of_presheaf_isOpenImmersion hg
  have hcl : IsClosed (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ :=
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2).isClosed_compl
  refine ⟨hV, hU, isEtale_of_isOpenImmersion B S hS hg, hcl, ?_⟩
  set T := reducedClosedSubspace B S hS W hW _ hcl
  have hTalg := isAlgebraicSpace_reducedClosedSubspace B S hS W hW _ hcl
  have hQ := isOpenSubspace_subfunctorRange B S hS hV hg
  obtain ⟨t, ht⟩ := (factorsThrough_openSubspace_iff_points B S hS hW hTalg
    (Subfunctor.range g) hQ T.ι).2 (by
      rw [range_pointsMap_ι_reducedClosedSubspace]
      refine h.trans ?_
      rintro _ ⟨v, rfl⟩
      refine ⟨pointsMap B S hS _ (Subfunctor.toRange g) v, ?_⟩
      rw [← pointsMap_comp_apply, Subfunctor.toRange_ι])
  let t' : T.toFunctor ⟶ V := t ≫ inv (Subfunctor.toRange g)
  have e1 : inv (Subfunctor.toRange g) ≫ g = (Subfunctor.range g).ι := by
    rw [IsIso.inv_comp_eq, Subfunctor.toRange_ι]
  have hg' : t' ≫ g = T.ι := by
    change (t ≫ inv (Subfunctor.toRange g)) ≫ g = T.ι
    rw [Category.assoc, e1, ht]
  have sq := Subfunctor.isPullback_preimage g T
  refine ⟨⟨sq.lift (𝟙 _) t' (by simp [hg']), ?_, sq.lift_fst _ _ _⟩⟩
  apply sq.hom_ext
  · simp
  · rw [← cancel_mono g]
    simp only [Category.assoc, sq.lift_snd, hg', Category.id_comp]
    exact sq.w

/-- The fibre product of two morphisms with disjoint images has no points. -/
theorem isEmpty_points_pullback_of_disjoint {A C W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : A ⟶ W) (g : C ⟶ W)
    (h : Disjoint (Set.range (pointsMap B S hS A f)) (Set.range (pointsMap B S hS C g))) :
    IsEmpty (points B S hS (pullback f g)) :=
  ⟨fun x ↦ Set.disjoint_left.1 h ⟨pointsMap B S hS _ (pullback.fst f g) x, rfl⟩
    ⟨pointsMap B S hS _ (pullback.snd f g) x, by
      rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, pullback.condition]⟩⟩

/-- A module on an algebraic space without points is zero. -/
theorem isZero_modules_of_isEmpty_points (X : AlgebraicSpaces B S hS)
    (hX : IsEmpty (points B S hS X.1)) (M : Modules.{u, u} B S hS X.1 X.2) : IsZero M := by
  refine _root_.isZero_of_faithful (SheafOfModules.toSheaf _) ?_
  refine _root_.isZero_of_faithful (sheafToPresheaf _ _) ?_
  refine Functor.isZero _ fun V ↦ ?_
  refine CategoryTheory.Sheaf.isZero_obj_of_bot_mem
    ((SheafOfModules.toSheaf _).obj M) (V := V.unop) ?_
  refine SmallEtale.bot_mem_topology B S hS X.1 _ ⟨fun x ↦ hX.false ?_⟩
  exact pointsMap B S hS _ V.unop.obj.hom ((schemePointsHomeomorph B S hS _).symm x)

/-- The cohomology of a module on an algebraic space without points is zero. -/
theorem isZero_rightDerived_globalSectionsAb_of_isEmpty_points (X : AlgebraicSpaces B S hS)
    (hX : IsEmpty (points B S hS X.1)) (M : Modules.{u, u} B S hS X.1 X.2) (q : ℕ) :
    IsZero (((globalSectionsAb B S hS X).rightDerived q).obj M) :=
  Functor.map_isZero _ (isZero_modules_of_isEmpty_points B S hS X hX M)

/-- If `Hⁿ` is zero on the quasi-coherent modules on `Y`, then `Hⁿ(W, j_*j^*F) = 0` for `j : Y ⟶ W`
étale and `F` quasi-coherent on `W`. -/
private theorem isZero_restrictPush_of_forall_isQuasicoherentOnSite {Y W : AlgebraicSpaces B S hS}
    (j : Y ⟶ W) (hj : IsEtale B S hS j.hom) (F : Modules.{u, u} B S hS W.1 W.2)
    (hF : F.IsQuasicoherentOnSite) (n : ℕ)
    (h : ∀ G : Modules.{u, u} B S hS Y.1 Y.2, G.IsQuasicoherentOnSite →
      IsZero (((globalSectionsAb B S hS Y).rightDerived n).obj G)) :
    IsZero ((((etaleModulePullback.{u, u} B S hS j hj ⋙ modulePushforward B S hS j) ⋙
        globalSectionsAb B S hS W).rightDerived n).obj F) :=
  (h _ (isQuasicoherentOnSite_etaleModulePullback B S hS j hj F hF)).of_iso
    (rightDerivedGlobalSectionsAbRestrictPushIso B S hS j hj F n)

/-- For a morphism `f : V ⟶ W` and an open subspace `U'` of `W`, the projection `V ×_W U' ⟶ V` is an
open immersion. -/
private theorem isOpenImmersion_pullback_fst_ι {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V) (f : V ⟶ W.1)
    {U' : Subfunctor W.1} (hU' : IsOpenSubspace B S hS U')
    (hP : IsAlgebraicSpace B S hS (pullback f U'.ι)) :
    IsOpenImmersion B S hS (pullback.fst f U'.ι) := by
  let P : AlgebraicSpaces B S hS := ⟨pullback f U'.ι, hP⟩
  let VA : AlgebraicSpaces B S hS := ⟨V, hV⟩
  let W' : AlgebraicSpaces B S hS := ⟨U'.toFunctor, hU'.1⟩
  have hsqA : IsPullback (ObjectProperty.homMk (pullback.snd f U'.ι) : P ⟶ W')
      (ObjectProperty.homMk (pullback.fst f U'.ι) : P ⟶ VA)
      (ObjectProperty.homMk U'.ι : W' ⟶ W) (ObjectProperty.homMk f : VA ⟶ W) :=
    IsPullback.of_map_of_faithful
      (F := ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))
      (IsPullback.of_hasPullback f U'.ι).flip
  exact isOpenImmersion_of_isPullback B S hS hsqA hU'.2

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-compact,
quasi-separated and of dimension at most `0`, and `V` affine. If `U'` is a quasi-compact open
subspace of `W` disjoint from `U`, then `H¹(U', G) = 0` for every quasi-coherent `G`. -/
private theorem isZero_rightDerived_globalSectionsAb_one_of_disjoint
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor W.1}
    {f : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 U f)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hdim : dimension B S hS W.1 W.2 ≤ 0) (hV : IsAffineSpace B S hS V)
    {U' : Subfunctor W.1} (hU' : IsOpenSubspace B S hS U')
    (hU'qc : IsQuasiCompactSpace B S hS U'.toFunctor)
    (hdisj : Disjoint (Set.range (pointsMap B S hS U.toFunctor U.ι))
      (Set.range (pointsMap B S hS U'.toFunctor U'.ι)))
    (G : Modules.{u, u} B S hS U'.toFunctor hU'.1) (hG : G.IsQuasicoherentOnSite) :
    IsZero (((globalSectionsAb B S hS ⟨U'.toFunctor, hU'.1⟩).rightDerived 1).obj G) := by
  let W' : AlgebraicSpaces B S hS := ⟨U'.toFunctor, hU'.1⟩
  have hsq2 : IsElementaryDistinguishedSquare B S hS W'.2 (U.preimage U'.ι)
      (pullback.snd f U'.ι) :=
    isElementaryDistinguishedSquare_preimage B S hS W.2 hU'.1 U f hsq U'.ι
  have hempty2 : IsEmpty (points B S hS (U.preimage U'.ι).toFunctor) := ⟨fun x ↦
    Set.disjoint_left.1 hdisj ⟨pointsMap B S hS _ (U.fromPreimage U'.ι) x, rfl⟩
      ⟨pointsMap B S hS _ (U.preimage U'.ι).ι x, by
        rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.fromPreimage_ι]⟩⟩
  refine isZero_rightDerived_globalSectionsAb_succ_of_eds B S hS
    (W := W') hsq2 G 0 ?_ ?_ ?_
  · exact isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
      (isEtale_edsOpenHom B S hS hsq2) G hG 1
      fun _ _ ↦ isZero_rightDerived_globalSectionsAb_of_isEmpty_points B S hS _ hempty2 _ 1
  · refine isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
      (isEtale_edsEtaleHom B S hS hsq2) G hG 1 fun N hN ↦ ?_
    let i : edsEtale B S hS hsq2 ⟶ ⟨V, hsq.isAlgebraicSpace⟩ :=
      ObjectProperty.homMk (pullback.fst f U'.ι)
    have hdimV : dimension B S hS V hsq.isAlgebraicSpace ≤ (0 : ℕ) :=
      (dimension_le_of_isEtale B S hS hsq.isAlgebraicSpace W.2 f hsq.isEtale).trans hdim
    exact isZero_rightDerived_globalSectionsAb_of_isOpenImmersion_of_isAffineSpace B S hS i
      (isOpenImmersion_pullback_fst_ι B S hS hsq.isAlgebraicSpace f hU' hsq2.isAlgebraicSpace)
      hV 0 1 hdimV zero_le_one zero_lt_one
      (isQuasiCompactSpace_pullback B S hS f U'.ι hsq.isAlgebraicSpace W.2
        (IsAffineSpace.isQuasiCompactSpace hV) hU'qc hWqs) _ hN
  · exact isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
      (isEtale_edsInterHom B S hS hsq2) G hG 0 fun _ _ ↦
      isZero_rightDerived_globalSectionsAb_of_isEmpty_points B S hS _
        ⟨fun x ↦ hempty2.false (pointsMap B S hS _ (pullback.fst _ _) x)⟩ _ 0

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-compact,
quasi-separated and of dimension at most `0`, `U` quasi-compact and `V` affine. If `H¹` is zero on
the quasi-coherent modules on `U`, then it is zero on those on `W`. -/
theorem isZero_rightDerived_globalSectionsAb_one_of_eds_of_dimension_le_zero
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor W.1}
    {f : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 U f)
    (hWqc : IsQuasiCompactSpace B S hS W.1)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hdim : dimension B S hS W.1 W.2 ≤ 0) (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hV : IsAffineSpace B S hS V)
    (hU1 : ∀ G : Modules.{u, u} B S hS U.toFunctor hsq.isOpenSubspace.1,
      G.IsQuasicoherentOnSite → IsZero (((globalSectionsAb B S hS
        ⟨U.toFunctor, hsq.isOpenSubspace.1⟩).rightDerived 1).obj G))
    (F : Modules.{u, u} B S hS W.1 W.2) (hF : F.IsQuasicoherentOnSite) :
    IsZero (((globalSectionsAb B S hS W).rightDerived 1).obj F) := by
  have hUo := hsq.isOpenSubspace
  have hcl := isClosed_range_pointsMap_ι_of_dimension_le_zero B S hS W.2 hWqc hWqs hdim U hUo hUqc
  let U'o := (openSubspacesOrderIso B S hS W.1 W.2).symm ⟨_, hcl.isOpen_compl⟩
  let U' : Subfunctor W.1 := U'o.1
  have hU' : IsOpenSubspace B S hS U' := U'o.2
  have hU'range : Set.range (pointsMap B S hS U'.toFunctor U'.ι) =
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ := by
    rw [← openSubspacesOrderIso_apply B S hS W.1 W.2 U'o]
    simp [U'o]
  have hsq1 := isElementaryDistinguishedSquare_of_compl_subset B S hS W.2 U hUo hU'.1 U'.ι
    hU'.2 hU'range.ge
  have hdisj : Disjoint (Set.range (pointsMap B S hS U.toFunctor U.ι))
      (Set.range (pointsMap B S hS U'.toFunctor U'.ι)) := hU'range ▸ disjoint_compl_right
  have hU'qc : IsQuasiCompactSpace B S hS U'.toFunctor := by
    have : CompactSpace (points B S hS W.1) :=
      compactSpace_points_of_isQuasiCompactSpace B S hS W.2 hWqc
    refine isQuasiCompactSpace_of_isCompact_range B S hS W.2 hU' ?_
    rw [hU'range]
    exact (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hUo.2).isClosed_compl.isCompact
  refine isZero_rightDerived_globalSectionsAb_succ_of_eds B S hS hsq1 F 0 ?_ ?_ ?_
  · exact isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
      (isEtale_edsOpenHom B S hS hsq1) F hF 1 hU1
  · refine isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
      (isEtale_edsEtaleHom B S hS hsq1) F hF 1 fun G hG ↦
      isZero_rightDerived_globalSectionsAb_one_of_disjoint B S hS hsq hWqs hdim hV hU' hU'qc
        hdisj G hG
  · exact isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
      (isEtale_edsInterHom B S hS hsq1) F hF 0 fun _ _ ↦
      isZero_rightDerived_globalSectionsAb_of_isEmpty_points B S hS _
        (isEmpty_points_pullback_of_disjoint B S hS U.ι U'.ι hdisj) _ 0

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, `U`
quasi-compact and `V` affine of dimension at most `d`, where `0 < d`. Then `Hᵈ(U ×_W V, G) = 0` for
every quasi-coherent `G`. -/
private theorem isZero_rightDerived_globalSectionsAb_edsInter_of_dimension_le
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor W.1}
    {f : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 U f)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1) (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hV : IsAffineSpace B S hS V) {d : ℕ}
    (hdimV : dimension B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ≤ d) (hd : 0 < d)
    (G : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2)
    (hG : G.IsQuasicoherentOnSite) :
    IsZero (((globalSectionsAb B S hS (edsInter B S hS hsq)).rightDerived d).obj G) := by
  have hsnd : IsOpenImmersion B S hS (edsSnd B S hS hsq).hom :=
    isOpenImmersion_of_isPullback B S hS (isPullback_edsInter B S hS hsq) hsq.isOpenSubspace.2
  have hPqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1 :=
    isQuasiCompactSpace_pullback B S hS _ _ (edsOpen B S hS hsq).2 W.2 hUqc
      (IsAffineSpace.isQuasiCompactSpace hV) hWqs
  exact isZero_rightDerived_globalSectionsAb_of_isOpenImmersion_of_isAffineSpace B S hS
    (edsSnd B S hS hsq) hsnd hV d d hdimV le_rfl hd hPqc G hG

/-- Let `X` be a quasi-compact and quasi-separated algebraic space with `dim X ≤ d`. Then `Hᑫ(X, F)
= 0` for every quasi-coherent `𝒪_X`-module `F` and every `q > d`. -/
theorem isZero_rightDerived_globalSectionsAb_of_dimension_le (d : ℕ)
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hdim : dimension B S hS X.1 X.2 ≤ d) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (q : ℕ) (hq : d < q) :
    IsZero (((globalSectionsAb B S hS X).rightDerived q).obj F) := by
  refine qcqs_induction_on_self B S hS X hXqc hXqs
    (fun Y _ ↦ ∀ (hY : IsAlgebraicSpace B S hS Y) (F : Modules.{u, u} B S hS Y hY),
      F.IsQuasicoherentOnSite → ∀ q : ℕ, d < q →
        IsZero (((globalSectionsAb B S hS ⟨Y, hY⟩).rightDerived q).obj F)) ?_ ?_ X.2 F hF q hq
  · exact fun V hVaff hY F hF q hq ↦
      (isZero_rightDerived_globalSectionsAb_iff B S hS ⟨V.1.left.1, hY⟩ F q).2
        (isZero_rightDerived_globalSections_of_isAffineSpace B S hS ⟨V.1.left.1, hY⟩ hVaff F hF q
          (Nat.zero_lt_of_lt hq))
  · intro W V U f _ hsq hWqc hWqs hUqc hVaff hPU hPV hPP hY F hF q hq
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq)
    by_cases h0 : d = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact isZero_rightDerived_globalSectionsAb_one_of_eds_of_dimension_le_zero B S hS
        (W := W.1.left) hsq hWqc hWqs
        ((dimension_le_of_isEtale B S hS W.1.left.2 X.2 W.1.hom.hom W.2).trans hdim) hUqc hVaff
        (fun G hG ↦ hPU hsq.isOpenSubspace.1 G hG 1 Nat.zero_lt_one) F hF
    refine isZero_rightDerived_globalSectionsAb_succ_of_eds B S hS hsq F n ?_ ?_ ?_
    · exact isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
        (isEtale_edsOpenHom B S hS hsq) F hF (n + 1)
        fun G hG ↦ hPU (edsOpen B S hS hsq).2 G hG (n + 1) hq
    · exact isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
        (isEtale_edsEtaleHom B S hS hsq) F hF (n + 1)
        fun G hG ↦ hPV (edsEtale B S hS hsq).2 G hG (n + 1) hq
    · refine isZero_restrictPush_of_forall_isQuasicoherentOnSite B S hS _
        (isEtale_edsInterHom B S hS hsq) F hF n fun G hG ↦
          if hn : d < n then hPP (edsInter B S hS hsq).2 G hG n hn else ?_
      have hnd : d = n := le_antisymm (Nat.lt_succ_iff.1 hq) (not_lt.1 hn)
      exact isZero_rightDerived_globalSectionsAb_edsInter_of_dimension_le B S hS (W := W.1.left)
        hsq hWqs hUqc hVaff ((dimension_le_of_isEtale B S hS V.1.left.2 X.2 V.1.hom.hom V.2).trans
          (hnd ▸ hdim)) (Nat.pos_of_ne_zero fun h ↦ h0 ⟨hnd.trans h, h⟩) G hG

end AlgebraicGeometry.Space
