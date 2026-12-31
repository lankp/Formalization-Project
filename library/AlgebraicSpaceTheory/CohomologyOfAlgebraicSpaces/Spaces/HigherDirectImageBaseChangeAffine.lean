/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageBaseChangeAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseHigherDirectImageAcyclic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyPullbackMapResolution
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMapIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeTranspose
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsPullbackBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.PushforwardInjectiveChartCohomology
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeHigher
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMapHorizontal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TerminalAffineChartIso
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.ChaoticComparisonMorphism
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.DerivedCategories.BaseChangeSquareGlobalSections
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import SchemeTheory.CohomologyOfSchemes.FlatModuleCohomologyBaseChange.DerivedLocality
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsSquareComparison

/-!
# Flat base change of higher direct images over affine bases

Let `X' = X ×_Y Y'` be a cartesian square with affine bases, `g : Y' ⟶ Y` flat, `f : X ⟶ Y`
quasi-compact and quasi-separated, `I` an injective resolution of a quasi-coherent module `𝓕` on `X`
and `J` one of `𝓕' = (g')^* 𝓕`. The morphism of complexes `g^* f_* I ⟶ f'_* J` is an isomorphism on
cohomology: this can be tested on global sections, where it is the flat base change of cohomology.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.RightDerivedCoEdge (homologyToMapHomology unitHomologicalComplex)

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace BaseChangeDiagram

variable (D : BaseChangeDiagram B S hS)

/-- The isomorphisms `Γ(Y, g_* 𝓝) ≅ Γ(Y', 𝓝)` commute with `f_* g'_* ≅ g_* f'_*`. -/
theorem globalSectionsPushforwardIsoSite_squareComparison_hom
    (N : Modules.{u, u} B S hS D.X'.1 D.X'.2) :
    (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.Y.1 D.Y.2).O)).map
        ((modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w).hom.app N) ≫
      (globalSectionsPushforwardIsoSite B S hS D.g).hom.app
        ((modulePushforward B S hS D.f').obj N) ≫
      (globalSectionsRestrictScalars B S hS D.g).map
        ((globalSectionsPushforwardIsoSite B S hS D.f').hom.app N) =
    (globalSectionsPushforwardIsoSite B S hS D.f).hom.app ((modulePushforward B S hS D.g').obj N) ≫
      (globalSectionsRestrictScalars B S hS D.f).map
        ((globalSectionsPushforwardIsoSite B S hS D.g').hom.app N) ≫
      D.restrictScalarsSquareIso.hom.app ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).obj N) := by
  rw [modulePushforwardSquareComparisonIso_hom]
  exact ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact globalSectionsPushforwardIsoSite_squareComparison D.f D.g D.f' D.g' D.isPullback.w N s)

section Resolutions

attribute [local instance 10000] modulesAbelianSmallEtale
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

variable (hg : IsFlat B S hS D.g.hom)

include hg in
/-- If `g` is flat, then `(g')^*` preserves finite limits. -/
theorem preservesFiniteLimits_pullback_g' :
    PreservesFiniteLimits (modulePullback B S hS D.g') :=
  preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS D.g' (D.isFlat_g' hg)

/-- The inverse image `(g')^* I` is a resolution of `𝓕'`. -/
private theorem quasiIso_mapι_pullback_g' (hg : IsFlat B S hS D.g.hom) :
    QuasiIso (DCAG.RightDerivedComp.mapι (modulePullback B S hS D.g')
      (injectiveResolution D.F)) := by
  have := D.preservesFiniteLimits_pullback_g' hg
  have := preservesFiniteColimits_modulePullback_smallEtale B S hS D.g'
  exact DCAG.RightDerivedComp.quasiIso_mapι (modulePullback B S hS D.g')
    (injectiveResolution D.F)
    (fun n hn ↦ Functor.isZero_rightDerived_of_exact (modulePullback B S hS D.g') D.F n hn)

/-- The morphism `(g')^* I ⟶ J` over `𝓕'`. -/
def resolutionComparison :
    ((modulePullback B S hS D.g').mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution D.F).cocomplex ⟶ (injectiveResolution D.pulledBack).cocomplex :=
  have := D.preservesFiniteLimits_pullback_g' hg
  have := preservesFiniteColimits_modulePullback_smallEtale B S hS D.g'
  have := DCAG.RightDerivedComp.quasiIso_mapι (modulePullback B S hS D.g')
    (injectiveResolution D.F)
    (fun n hn ↦ Functor.isZero_rightDerived_of_exact (modulePullback B S hS D.g') D.F n hn)
  DCAG.RightDerivedComp.descOfResolution
    (DCAG.RightDerivedComp.mapι (modulePullback B S hS D.g') (injectiveResolution D.F))
    (injectiveResolution D.pulledBack)

/-- The morphism `(g')^* I ⟶ J` is a quasi-isomorphism. -/
theorem quasiIso_resolutionComparison : QuasiIso (D.resolutionComparison hg) := by
  have := D.quasiIso_mapι_pullback_g' hg
  have h := DCAG.RightDerivedComp.comp_descOfResolution
    (DCAG.RightDerivedComp.mapι (modulePullback B S hS D.g') (injectiveResolution D.F))
    (injectiveResolution D.pulledBack)
  have : QuasiIso (DCAG.RightDerivedComp.mapι (modulePullback B S hS D.g')
      (injectiveResolution D.F) ≫ D.resolutionComparison hg) := by
    rw [resolutionComparison, h]; infer_instance
  exact quasiIso_of_comp_left (DCAG.RightDerivedComp.mapι (modulePullback B S hS D.g')
    (injectiveResolution D.F)) _

/-- The morphism `(g')^* I ⟶ J` commutes with the augmentations. -/
theorem resolutionComparison_f_zero :
    (modulePullback B S hS D.g').map ((injectiveResolution D.F).ι.f 0) ≫
      (D.resolutionComparison hg).f 0 = (injectiveResolution D.pulledBack).ι.f 0 := by
  have := D.quasiIso_mapι_pullback_g' hg
  have h := congrArg (fun φ ↦ HomologicalComplex.Hom.f φ 0)
    (DCAG.RightDerivedComp.comp_descOfResolution
      (DCAG.RightDerivedComp.mapι (modulePullback B S hS D.g') (injectiveResolution D.F))
      (injectiveResolution D.pulledBack))
  simp only [HomologicalComplex.comp_f, DCAG.RightDerivedComp.mapι_f_zero] at h
  exact h

/-- The morphism `I ⟶ g'_* J` over the unit `𝓕 ⟶ g'_* 𝓕'`. -/
def unitLift : (injectiveResolution D.F).cocomplex ⟶
    ((modulePushforward B S hS D.g').mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution D.pulledBack).cocomplex :=
  unitHomologicalComplex (modulePullbackAdjunction B S hS D.g')
      (injectiveResolution D.F).cocomplex ≫
    ((modulePushforward B S hS D.g').mapHomologicalComplex (ComplexShape.up ℕ)).map
      (D.resolutionComparison hg)

/-- The morphism `I ⟶ g'_* J` commutes with the augmentations. -/
theorem unitLift_f_zero :
    (injectiveResolution D.F).ι.f 0 ≫ (D.unitLift hg).f 0 =
      (modulePullbackAdjunction B S hS D.g').unit.app D.F ≫
        (modulePushforward B S hS D.g').map ((injectiveResolution D.pulledBack).ι.f 0) := by
  have hn :=
    (modulePullbackAdjunction B S hS D.g').unit.naturality ((injectiveResolution D.F).ι.f 0)
  simp only [Functor.id_map, Functor.comp_map] at hn
  change (injectiveResolution D.F).ι.f 0 ≫
      (modulePullbackAdjunction B S hS D.g').unit.app ((injectiveResolution D.F).cocomplex.X 0) ≫
        (modulePushforward B S hS D.g').map ((D.resolutionComparison hg).f 0) = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact ((modulePushforward B S hS D.g').map_comp _ _).symm.trans
    (congrArg (modulePushforward B S hS D.g').map (D.resolutionComparison_f_zero hg))

end Resolutions

section PullbackChain

attribute [local instance 10000] modulesAbelianSmallEtale
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

variable (hg : IsFlat B S hS D.g.hom)

/-- The pullback `Hⁿ(X, 𝓕) ⟶ Hⁿ(X', 𝓕')` is induced by `I ⟶ g'_* J` on global sections. -/
theorem isoRightDerivedObj_inv_comp_cohomologyPullbackMap_g' (hY : IsAffineSpace B S hS D.Y.1)
    (hY' : IsAffineSpace B S hS D.Y'.1) (n : ℕ) :
    ((injectiveResolution D.F).isoRightDerivedObj (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)) n).inv ≫
        cohomologyPullbackMap B S hS D.g' (D.isAffineHom_g' hY hY') (D.isFlat_g' hg) D.F
          D.isQuasicoherent n =
      HomologicalComplex.homologyMap (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS D.X.1 D.X.2).O)).mapHomologicalComplex
            (ComplexShape.up ℕ)).map (unitHomologicalComplex (modulePullbackAdjunction B S hS D.g')
              (injectiveResolution D.F).cocomplex ≫
            ((modulePushforward B S hS D.g').mapHomologicalComplex (ComplexShape.up ℕ)).map
              (D.resolutionComparison hg)) ≫
          (NatTrans.mapHomologicalComplex (globalSectionsPushforwardIsoSite B S hS D.g').hom
            (ComplexShape.up ℕ)).app (injectiveResolution D.pulledBack).cocomplex) n ≫
        homologyToMapHomology (globalSectionsRestrictScalars B S hS D.g')
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj (injectiveResolution D.pulledBack).cocomplex) n ≫
        (globalSectionsRestrictScalars B S hS D.g').map
          ((injectiveResolution D.pulledBack).isoRightDerivedObj
            (globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS D.X'.1 D.X'.2).O)) n).inv := by
  refine (isoRightDerivedObj_inv_comp_cohomologyPullbackMap B S hS D.g' (D.isAffineHom_g' hY hY')
    (D.isFlat_g' hg) D.F D.isQuasicoherent (D.unitLift hg) (D.unitLift_f_zero hg) n).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg₂ (· ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n).symm
    (congrArg (· ≫ _)
      (DCAG.Cohomology.RightDerivedCoEdge.homologyToMapHomology_eq_mapExactHomologyIso_hom
        _ _ n).symm)

end PullbackChain

section Affine

attribute [local instance 10000] modulesAbelianSmallEtale
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

/-- The higher direct images of a quasi-coherent module along a quasi-compact and quasi-separated
morphism to an affine base are acyclic for global sections. -/
theorem acyclic_globalSections_rightDerived_pushforward {Z W : AlgebraicSpaces B S hS} (k : Z ⟶ W)
    (hW : IsAffineSpace B S hS W.1) (hkqc : IsQuasiCompact B S hS k.hom)
    (hkqs : IsQuasiSeparated B S hS k.hom) (M : Modules.{u, u} B S hS Z.1 Z.2)
    [M.IsQuasicoherentOnSite] (q : ℕ) :
    DCAG.RightDerivedComp.acyclic (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))
      (((modulePushforward B S hS k).rightDerived q).obj M) :=
  acyclicHigherDirectImages_of_isAffineSpace_of_affineTarget B S hS k hW hkqc hkqs M q

/-- For a quasi-compact and quasi-separated `k : Z ⟶ W` with `W` affine and an injective resolution
of a quasi-coherent module on `Z`, the cohomology of the global sections of its direct image is the
module of global sections of the cohomology. -/
theorem isIso_homologyToMapHomology_globalSections_pushforward {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (hW : IsAffineSpace B S hS W.1) (hkqc : IsQuasiCompact B S hS k.hom)
    (hkqs : IsQuasiSeparated B S hS k.hom) (M : Modules.{u, u} B S hS Z.1 Z.2)
    [M.IsQuasicoherentOnSite] (n : ℕ) :
    have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS W.1 W.2
    IsIso (homologyToMapHomology (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))
      (((modulePushforward B S hS k).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution M).cocomplex) n) :=
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS W.1 W.2
  DCAG.Cohomology.RightDerivedCoEdge.isIso_homologyToMapHomology_of_acyclic
    (globalSectionsFunctor.{u + 1, u, u, u} (ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))
    (((modulePushforward B S hS k).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution M).cocomplex)
    (fun q ↦ acyclicPushforwardOfInjective B S hS k
      ((injectiveResolution M).cocomplex.X q) ((injectiveResolution M).injective q))
    (fun q ↦ DCAG.Cohomology.RightDerivedCoEdge.acyclic_of_iso _
      ((injectiveResolution M).isoRightDerivedObj (modulePushforward B S hS k) q)
      (acyclic_globalSections_rightDerived_pushforward k hW hkqc hkqs M q)) n

/-- A morphism of modules that is bijective on global sections is bijective on a terminal chart. -/
theorem bijective_val_app_of_bijective_globalSections {Z : AlgebraicSpaces B S hS}
    {M N : Modules.{u, u} B S hS Z.1 Z.2} (φ : M ⟶ N) {V : SmallEtale B S hS Z.1}
    (hV : IsTerminal V)
    (h : Function.Bijective ((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)).map φ).hom) :
    Function.Bijective (φ.val.app (Opposite.op V)).hom := by
  have e : (φ.val.app (Opposite.op V)).hom = (sectionsEvalAddEquiv N hV) ∘
      ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)).map φ).hom ∘
        (sectionsEvalAddEquiv M hV).symm := by
    funext x
    exact (congrArg (φ.val.app (Opposite.op V)).hom
      ((sectionsEvalAddEquiv M hV).apply_symm_apply x)).symm
  rw [e]
  exact ((sectionsEvalAddEquiv N hV).bijective.comp h).comp
    (sectionsEvalAddEquiv M hV).symm.bijective

/-- For a quasi-compact and quasi-separated `k : Z ⟶ W` and an injective resolution of a
quasi-coherent module on `Z`, the cohomology of its direct image is quasi-coherent. -/
theorem isQuasicoherentOnSite_homology_pushforward_injectiveResolution
    {Z W : AlgebraicSpaces B S hS} (k : Z ⟶ W) (hkqc : IsQuasiCompact B S hS k.hom)
    (hkqs : IsQuasiSeparated B S hS k.hom) (M : Modules.{u, u} B S hS Z.1 Z.2)
    [M.IsQuasicoherentOnSite] (n : ℕ) :
    ((((modulePushforward B S hS k).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution M).cocomplex).homology n).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((injectiveResolution M).isoRightDerivedObj (modulePushforward B S hS k) n)
    (isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS k hkqc hkqs M n)

/-- For affine bases and a quasi-compact and quasi-separated `f`, the base change map on global
sections of the cohomology of `f_* I` is an isomorphism. -/
theorem isIso_globalSectionsPullbackBaseChange_homology
    (hqc : IsQuasiCompact B S hS D.f.hom) (hqs : IsQuasiSeparated B S hS D.f.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')] (n : ℕ) :
    IsIso (globalSectionsPullbackBaseChange B S hS D.g
        ((((modulePushforward B S hS D.f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (injectiveResolution D.F).cocomplex).homology n)) :=
  have := D.isQuasicoherent
  isIso_globalSectionsPullbackBaseChange B S hS D.g _ (baseChartHomDiagram B S hS D.g V₀ V₀')
    (isTerminalOfIsIsoChart B S hS D.Y' V₀') (isTerminalOfIsIsoChart B S hS D.Y V₀)
    (isQuasicoherentOnSite_homology_pushforward_injectiveResolution D.f hqc hqs D.F n)
    ‹IsAffine (chartScheme V₀')› ‹IsAffine (chartScheme V₀)›

/-- For affine bases, a flat `g` and a quasi-compact and quasi-separated `f`, the morphism
`g^* Hⁿ(f_* I) ⟶ Hⁿ(f'_* J)` is an isomorphism on global sections. -/
theorem isIso_globalSections_map_homologyMap_baseChange
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')] (n : ℕ) :
    have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS D.g hg
    have := preservesFiniteColimits_modulePullback_smallEtale B S hS D.g
    IsIso ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS D.Y'.1 D.Y'.2).O)).map
      (inv (homologyToMapHomology (modulePullback B S hS D.g)
        (((modulePushforward B S hS D.f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (injectiveResolution D.F).cocomplex) n) ≫
        HomologicalComplex.homologyMap
          (DCAG.Cohomology.RightDerivedCoEdge.baseChangeComplexMap
            (modulePullbackAdjunction B S hS D.g) (modulePullbackAdjunction B S hS D.g')
            (modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w)
            (injectiveResolution D.F).cocomplex (D.resolutionComparison hg)) n)) := by
  intro _ _
  have hY := isAffineSpace_of_isIso_chart B S hS D.Y V₀
  have hY' := isAffineSpace_of_isIso_chart B S hS D.Y' V₀'
  have hsq := AlgebraicSpaces.isPullback_hom _ _ _ D.isPullback
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS D.Y.1 D.Y.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS D.Y'.1 D.Y'.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS D.X.1 D.X.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS D.X'.1 D.X'.2
  have hqF := D.isQuasicoherent
  have hqF' := D.isQuasicoherentOnSite_pulledBack
  exact DCAG.Cohomology.RightDerivedCoEdge.isIso_globalSections_baseChange_homology
    (modulePullbackAdjunction B S hS D.g) (modulePullbackAdjunction B S hS D.g')
    (modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w)
    (globalSectionsPushforwardIsoSite B S hS D.f) (globalSectionsPushforwardIsoSite B S hS D.g)
    (globalSectionsPushforwardIsoSite B S hS D.f') (globalSectionsPushforwardIsoSite B S hS D.g')
    D.restrictScalarsSquareIso D.globalSectionsPushforwardIsoSite_squareComparison_hom
    (injectiveResolution D.F).cocomplex (D.resolutionComparison hg) n _ _ _
    (D.isoRightDerivedObj_inv_comp_cohomologyPullbackMap_g' hg hY hY' n)
    (ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1}
      (globalSectionsRingHomSite B S hS D.g))
    (globalSectionsPullbackMap B S hS D.g _) (globalSectionsPullbackMap_eq B S hS D.g _)
    (D.isIso_globalSectionsPullbackBaseChange_homology hqc hqs V₀ V₀' n)
    (D.affineCohomologyPullbackOverBase hg hY hY' n) rfl
    (D.isIso_affineCohomologyBaseChangeMap V₀ V₀' hg hqc hqs n)
    (isIso_homologyToMapHomology_globalSections_pushforward D.f hY hqc hqs D.F n)
    (isIso_homologyToMapHomology_globalSections_pushforward D.f' hY'
      (isQuasiCompact_of_isPullback B S hS hsq hqc) (isQuasiSeparated_of_isPullback B S hS hsq hqs)
      D.pulledBack n)

/-- For affine bases, a flat `g` and a quasi-compact and quasi-separated `f`, the morphism
`g^* f_* I ⟶ f'_* J` is an isomorphism on cohomology. -/
theorem isIso_homologyMap_baseChange_affine
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (DCAG.Cohomology.RightDerivedCoEdge.baseChangeComplexMap
        (modulePullbackAdjunction B S hS D.g) (modulePullbackAdjunction B S hS D.g')
        (modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w)
        (injectiveResolution D.F).cocomplex (D.resolutionComparison hg)) n) := by
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS D.g hg
  have := preservesFiniteColimits_modulePullback_smallEtale B S hS D.g
  have hqF := D.isQuasicoherent
  have hqF' := D.isQuasicoherentOnSite_pulledBack
  have hsq := AlgebraicSpaces.isPullback_hom _ _ _ D.isPullback
  have hH := isQuasicoherentOnSite_homology_pushforward_injectiveResolution D.f hqc hqs D.F n
  have hH' := isQuasicoherentOnSite_homology_pushforward_injectiveResolution D.f'
    (isQuasiCompact_of_isPullback B S hS hsq hqc) (isQuasiSeparated_of_isPullback B S hS hsq hqs)
    D.pulledBack n
  have hV₀' : IsTerminal V₀' := isTerminalOfIsIsoChart B S hS D.Y' V₀'
  have hΓθ := D.isIso_globalSections_map_homologyMap_baseChange hg hqc hqs V₀ V₀' n
  have hθ : IsIso (inv (homologyToMapHomology (modulePullback B S hS D.g)
      (((modulePushforward B S hS D.f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution D.F).cocomplex) n) ≫
      HomologicalComplex.homologyMap
        (DCAG.Cohomology.RightDerivedCoEdge.baseChangeComplexMap
          (modulePullbackAdjunction B S hS D.g) (modulePullbackAdjunction B S hS D.g')
          (modulePushforwardSquareComparisonIso D.f D.g D.f' D.g' D.isPullback.w)
          (injectiveResolution D.F).cocomplex (D.resolutionComparison hg)) n) :=
    isIso_of_bijective_val_app_isTerminal B S hS D.Y'
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS D.g _ hH) hH' _ hV₀'
      ‹IsAffine (chartScheme V₀')›
      (bijective_val_app_of_bijective_globalSections _ hV₀' (ConcreteCategory.bijective_of_isIso _))
  exact IsIso.of_isIso_comp_left (inv (homologyToMapHomology (modulePullback B S hS D.g)
      (((modulePushforward B S hS D.f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution D.F).cocomplex) n)) _

end Affine

end BaseChangeDiagram

end AlgebraicGeometry.Space
