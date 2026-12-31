/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackStageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldPointGaloisDescent
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Quot.CoherentSituationProjection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartOfOpenMorphismLift
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Stacks.InvertibleCoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealFiniteType
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubschemeOfIdeal
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.QuasiFiniteAtComposition
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkInSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartRestriction
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartwiseVanishing
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Quot.CoherentStackLimitSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Representable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ModificationsHenselianLocalRing
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionFlatDirectImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleUnitEpi
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePushforwardQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleEtaleChartTransport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionToOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeIdEtaleChartTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionIdChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelianSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointOfFieldValuedPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.Enlargement
public import Preliminaries.Categories.Monoidal.ActionGroupoid
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleFaithfullyFlatDescent
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleFinitePresentation
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
public import SchemeTheory.MoreOnFlatness.Flattening.VanishingAfterBaseChange
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullbackFibre
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import SchemeTheory.PicardSchemesOfCurves.Group
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitContainment

/-!
# The inverse system `X ×_Y T_k` of base changes above a stage

Let `f : X ⟶ Y` be of finite presentation as in Situation 08KB, `T = lim T_j` a cofiltered limit of
affine schemes of the big fppf site, taken in schemes, and `g : T_i ⟶ Y`.  The schemes `T_k` for
`k ⟶ i` and `T` lie over `Y` by `g`.  The base changes `X_k = X ×_Y T_k` are quasi-compact and
quasi-separated algebraic spaces with affine transition morphisms, their limit is `X_T = X ×_Y T`,
and the limits of the affine charts of the system lie in the site.

## Main definitions

* `AlgebraicGeometry.Space.CoherentSituation.stageTestSystem`,
  `AlgebraicGeometry.Space.CoherentSituation.stageTestCone`: the schemes `T_k` and `T` over `Y`.
* `AlgebraicGeometry.Space.CoherentSituation.stageSpaceSystem`,
  `AlgebraicGeometry.Space.CoherentSituation.stageSpaceCone`: the base changes `X_k` and `X_T`.

## Main results

* `AlgebraicGeometry.Space.CoherentSituation.isLimitStageSpaceCone`: `X_T = lim X_k`.
* `AlgebraicGeometry.Space.CoherentSituation.siteContainsBaseChangeLimits_stageSpaceSystem`
* `AlgebraicGeometry.Space.CoherentSituation.isAffineHom_stageSpaceSystem_map`

## References

* [Stacks Project, Tag 08KD](https://stacks.math.columbia.edu/tag/08KD)
* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
* [Stacks Project, Tag 07XL](https://stacks.math.columbia.edu/tag/07XL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.CoherentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (D : CoherentSituation B S hS)

/-! ### Quasi-compactness and quasi-separatedness over an affine test scheme -/

/-- The base change `X_T` to an affine scheme `T` over `Y` is quasi-compact. -/
theorem isQuasiCompactSpace_space (T : SchemesOver D.Y)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T.left)) :
    IsQuasiCompactSpace B S hS (D.space T).1 :=
  isQuasiCompactSpace_of_isFinitePresentation B S hS (D.projection T).hom
    ((schemeSpaceFunctor B S hS).obj T.left).2
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS T.left hT) (D.isFinitePresentation_projection T)

/-- The base change `X_T` to an affine scheme `T` over `Y` is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_space (T : SchemesOver D.Y)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T.left)) :
    IsAbsolutelyQuasiSeparated B S hS (D.space T).1 :=
  isAbsolutelyQuasiSeparated_of_isFinitePresentation B S hS (D.space T).2
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS _
      ⟨T.left, inferInstance, ⟨Functor.RepresentableBy.yoneda T.left⟩⟩)
    (D.isFinitePresentation_projection T)

/-! ### The system of test schemes above a stage -/

section Stage

variable {I : Type u} [Category.{u} I] (E : I ⥤ BigAffineFppf B S hS) (c : Cone E) {i : I}
  (g : (schemeSpaceFunctor B S hS).obj ((BigAffineFppf.inclusion B S hS).obj (E.obj i)) ⟶ D.Y)

/-- A scheme over `T_i` as a scheme over `Y`. -/
abbrev stageTest {U : BigFppfOver B S hS}
    (h : U ⟶ (BigAffineFppf.inclusion B S hS).obj (E.obj i)) : SchemesOver D.Y :=
  CostructuredArrow.mk ((schemeSpaceFunctor B S hS).map h ≫ g)

/-- The schemes `T_k` over `Y` for `k ⟶ i`, with the structure morphisms `T_k ⟶ T_i ⟶ Y`. -/
noncomputable def stageTestSystem : Over i ⥤ SchemesOver D.Y where
  obj k := D.stageTest E g ((BigAffineFppf.inclusion B S hS).map (E.map k.hom))
  map {k k'} m := CostructuredArrow.homMk ((BigAffineFppf.inclusion B S hS).map (E.map m.left))
    (by
      dsimp
      rw [← Category.assoc, ← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom,
        ← E.map_comp, Over.w m])
  map_id k := by
    apply CostructuredArrow.hom_ext
    simp
  map_comp m m' := by
    apply CostructuredArrow.hom_ext
    simp

/-- The scheme `T` over `Y`, with the structure morphism `T ⟶ T_i ⟶ Y`, and its projections to the
`T_k`. -/
noncomputable def stageTestCone : Cone (D.stageTestSystem E g) where
  pt := D.stageTest E g ((BigAffineFppf.inclusion B S hS).map (c.π.app i))
  π :=
    { app k := CostructuredArrow.homMk ((BigAffineFppf.inclusion B S hS).map (c.π.app k.left))
        (by
          dsimp [stageTestSystem]
          rw [← Category.assoc, ← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom,
            c.w])
      naturality k k' m := by
        apply CostructuredArrow.hom_ext
        change 𝟙 _ ≫ (BigAffineFppf.inclusion B S hS).map (c.π.app k'.left) =
          (BigAffineFppf.inclusion B S hS).map (c.π.app k.left) ≫
            (BigAffineFppf.inclusion B S hS).map (E.map m.left)
        rw [Category.id_comp, ← Functor.map_comp, c.w] }

/-- If `T` is the limit of the `T_j` in schemes, it represents the limit of the presheaves
`h_{T_k}`. -/
noncomputable def isLimitStageTestCone [IsCofiltered I]
    (hc : IsLimit ((BigAffineFppf.toScheme B S hS).mapCone c)) :
    IsLimit ((CostructuredArrow.proj _ D.Y ⋙ yoneda).mapCone (D.stageTestCone E c g)) :=
  isLimitAffineYonedaMapCone (Over.forget i ⋙ E) (c.whisker (Over.forget i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) _).symm hc)

/-- The limits of the affine charts of the system `T_k` lie in the site. -/
theorem siteContainsBaseChangeLimits_stageTestSystem [IsCofiltered I]
    (hc : IsLimit ((BigAffineFppf.toScheme B S hS).mapCone c)) :
    SiteContainsBaseChangeLimits B S hS
      (D.stageTestSystem E g ⋙ CostructuredArrow.proj _ D.Y ⋙ yoneda) :=
  (SiteContainsBaseChangeLimits.of_isLimit_toScheme (E ⋙ BigAffineFppf.inclusion B S hS)
    (c := (BigAffineFppf.inclusion B S hS).mapCone c) hc).comp_overForget i

/-! ### The system of base changes above a stage -/

/-- The inverse system of the presheaves `X_k = X ×_Y T_k` for `k ⟶ i`. -/
noncomputable abbrev stageSpaceSystem : Over i ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  testBaseChangeSystem D.f (D.stageTestSystem E g)

/-- The cone over the `X_k` with vertex `X_T = X ×_Y T` and the projections induced by `T ⟶ T_k`. -/
noncomputable abbrev stageSpaceCone : Cone (D.stageSpaceSystem E g) :=
  (baseChangeOver D.f ⋙ Over.forget D.X ⋙ ObjectProperty.ι _).mapCone (D.stageTestCone E c g)

/-- `X_T = lim X_k`. -/
noncomputable def isLimitStageSpaceCone [IsCofiltered I]
    (hc : IsLimit ((BigAffineFppf.toScheme B S hS).mapCone c)) :
    IsLimit (D.stageSpaceCone E c g) :=
  isLimitTestBaseChangeSystem D.f _ _ (D.isLimitStageTestCone E c g hc)

/-- The limits of the affine charts of the system `X_k` lie in the site. -/
theorem siteContainsBaseChangeLimits_stageSpaceSystem [IsCofiltered I]
    (hc : IsLimit ((BigAffineFppf.toScheme B S hS).mapCone c)) :
    SiteContainsBaseChangeLimits B S hS (D.stageSpaceSystem E g) :=
  siteContainsBaseChangeLimits_testBaseChangeSystem D.f _
    (D.siteContainsBaseChangeLimits_stageTestSystem E c g hc)

/-- The morphisms `X_k ⟶ X_{k'}` are affine. -/
theorem isAffineHom_stageSpaceSystem_map {k k' : Over i} (m : k ⟶ k') :
    IsAffineHom B S hS ((D.stageSpaceSystem E g).map m) := by
  have _ (k : Over i) : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((CostructuredArrow.proj _ D.Y).obj ((D.stageTestSystem E g).obj k))) :=
    (E.obj k.left).property
  exact IsAffineHom.of_isPullback (equifibered_testBaseChangeSystemToTest D.f _ m).flip
    (isAffineHom_yoneda_map B S hS _)

/-- The `X_k` are quasi-compact. -/
theorem isQuasiCompactSpace_stageSpaceSystem (k : Over i) :
    IsQuasiCompactSpace B S hS ((D.stageSpaceSystem E g).obj k) :=
  D.isQuasiCompactSpace_space _ (E.obj k.left).property

/-- The `X_k` are quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_stageSpaceSystem
    (k : Over i) :
    IsAbsolutelyQuasiSeparated B S hS ((D.stageSpaceSystem E g).obj k) :=
  D.isAbsolutelyQuasiSeparated_space _ (E.obj k.left).property

end Stage

end AlgebraicGeometry.Space.CoherentSituation
