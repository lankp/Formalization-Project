/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackLimitModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Quot.PicardDescent.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackSpanIso
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberPerMemberIsoDirect
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import SchemeTheory.Descent.QuasiCoherent.SigmaSummands
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffectiveUnconditional
public import SchemeTheory.Descent.QuasiCoherent.ZariskiTransitionExists
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FamilyPullback
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackFlatReflection
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDatumSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMorphismHomDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FormallySmooth.EtaleCovering
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FpqcChartFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModulePullback
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcSourceLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.RepresentedZariskiModuleBase
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FpqcCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringAtlas
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingCovering
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Quot.CoherentStackStageSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleColimitTheorem
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.Data.Fintype.Sum
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory

/-!
# Stacks 07V7 for a system of base changes `X ×_Y T_j`, on the base changes themselves

In Situation 08KB let `T_j` be a cofiltered system of test schemes over `Y` with a cone `T`, such
that the system of base changes `X_j = X ×_Y T_j` and its cone `X_T = X ×_Y T` satisfy the
hypotheses of Stacks 07V7
(`AlgebraicGeometry.Space.finitePresentationModule_isColimit_of_isLimit`). Stacks 07V7 is stated
for the stage spaces `stageAlgebraicSpace` of a system of presheaves; this file states its three
clauses for the base changes `X_{T_j}` of Stacks 08KB and the induced morphisms of base changes,
which is the form the descent of objects and of morphisms of `Coh_{X/Y}` in the proof of
Stacks 08KD consumes. It also records the form of the fullness clause for isomorphisms: an
isomorphism between inverse images on `X_T` is the restriction of an isomorphism at some stage.

## Main results

* `AlgebraicGeometry.Space.moduleHomRestrict_regroup`: restriction along `g` of a morphism on an
  inverse image along `p ≫ κ` is the restriction of the corresponding morphism on the iterated
  inverse image along `p` of the inverse images along `κ`.
* `AlgebraicGeometry.Space.CoherentSituation.finitePresentationModule_isColimit_baseChange`:
  Stacks 07V7, its three clauses, for the base changes `X_{T_j}`.

## Implementation notes

The stage spaces of Stacks 07V7 for the system of base changes are *definitionally*, but not
syntactically, the base changes `X_{T_j}`, and elaborating a morphism of modules across that
definitional equality does not finish. The proof therefore never compares modules on the two
spaces directly: it passes between them only through explicit identity morphisms of algebraic
spaces built with `CategoryTheory.ObjectProperty.homMk`, which are isomorphisms, and through
inverse images along them; see also the implementation notes of
`StacksFrontier/AlgebraicGeometry/Quot/CoherentStackLimitDescentEq.lean`.

## References

* [Stacks Project, Tag 07V7](https://stacks.math.columbia.edu/tag/07V7)
* [Stacks Project, Tag 08KD](https://stacks.math.columbia.edu/tag/08KD)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open QuasiCoherentDescent (pullbackComparison pullbackComparison_trans_hom
  pullbackComparison_trans_inv)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Restriction commutes with regrouping an iterated inverse image.** For `κ : Z' ⟶ Z`, a
morphism `y` between the inverse images along `p` of the inverse images along `κ` of two modules
on `Z`, read as a morphism between their inverse images along `p ≫ κ`, restricts along `g` to the
reading of the restriction of `y` along `g`. -/
theorem moduleHomRestrict_regroup {Z Z' P Q : AlgebraicSpaces B S hS} (κ : Z' ⟶ Z)
    (g : Q ⟶ P) (p : P ⟶ Z') (r : Q ⟶ Z') (h : g ≫ p = r)
    {M N : Modules.{u, u} B S hS Z.1 Z.2}
    (y : (modulePullback B S hS p).obj ((modulePullback B S hS κ).obj M) ⟶
      (modulePullback B S hS p).obj ((modulePullback B S hS κ).obj N))
    (h' : g ≫ p ≫ κ = r ≫ κ) :
    moduleHomRestrict M N g (p ≫ κ) (r ≫ κ) h'
        ((pullbackComparison B S hS p κ (p ≫ κ) rfl M).hom ≫ y ≫
          (pullbackComparison B S hS p κ (p ≫ κ) rfl N).inv) =
      (pullbackComparison B S hS r κ (r ≫ κ) rfl M).hom ≫
        moduleHomRestrict ((modulePullback B S hS κ).obj M) ((modulePullback B S hS κ).obj N)
          g p r h y ≫
        (pullbackComparison B S hS r κ (r ≫ κ) rfl N).inv := by
  subst h
  have t₁ := pullbackComparison_trans_hom B S hS g p κ (p ≫ κ) rfl (g ≫ p) rfl ((g ≫ p) ≫ κ)
    h' rfl M
  have t₂ := pullbackComparison_trans_inv B S hS g p κ (p ≫ κ) rfl (g ≫ p) rfl ((g ≫ p) ≫ κ)
    h' rfl N
  simp only [moduleHomRestrict, Functor.map_comp, Category.assoc]
  rw [reassoc_of% t₁, t₂]

namespace CoherentSituation

variable (D : CoherentSituation B S hS)

section StageModules

variable {J : Type u} [Category.{u} J] (F : J ⥤ SchemesOver D.Y) (cT : Cone F)

/-- The projections of the base changes along a cone of test schemes are compatible with the
transition morphisms. -/
theorem relativeMap_cone_comp {j k : J} (e : k ⟶ j) :
    D.relativeMap (cT.π.app k) ≫ D.relativeMap (F.map e) = D.relativeMap (cT.π.app j) :=
  (baseChangeMap_comp D.f _ _).symm.trans (congrArg (baseChangeMap D.f) (cT.w e))

variable (hZ : B.Contains (⊤_ Scheme.{u})) [IsCofiltered J]
  (hAff : ∀ {j k : J} (e : j ⟶ k), IsAffineHom B S hS ((testBaseChangeSystem D.f F).map e))
  (hQc : ∀ j, IsQuasiCompactSpace B S hS ((testBaseChangeSystem D.f F).obj j))
  (hQs : ∀ j, IsAbsolutelyQuasiSeparated B S hS hZ ((testBaseChangeSystem D.f F).obj j))
  (hc : IsLimit ((baseChangeOver D.f ⋙ Over.forget D.X ⋙ ObjectProperty.ι _).mapCone cT))
  (hL : SiteContainsBaseChangeLimits B S hS (testBaseChangeSystem D.f F))

include hZ hAff hQc hQs hc hL in
/-- **Stacks 07V7 for the base changes `X_{T_j} = X ×_Y T_j`.** Let `T_j` be a cofiltered system
of test schemes over `Y` with a cone `T` whose system of base changes satisfies the hypotheses of
Stacks 07V7. Inverse image along the morphisms `X_T ⟶ X_{T_j}` of base changes is

1. faithful in the colimit sense,
2. full in the colimit sense, through the restriction of morphisms of inverse images, and
3. essentially surjective in the colimit sense

on finitely presented modules. -/
theorem finitePresentationModule_isColimit_baseChange :
    (∀ (j : J) (M N : Modules.{u, u} B S hS (D.space (F.obj j)).1 (D.space (F.obj j)).2),
      M.IsFinitePresentationOnSite → N.IsFinitePresentationOnSite → ∀ φ ψ : M ⟶ N,
        (modulePullback B S hS (D.relativeMap (cT.π.app j))).map φ =
          (modulePullback B S hS (D.relativeMap (cT.π.app j))).map ψ →
        ∃ (k : J) (e : k ⟶ j), (modulePullback B S hS (D.relativeMap (F.map e))).map φ =
          (modulePullback B S hS (D.relativeMap (F.map e))).map ψ) ∧
    (∀ (j : J) (M N : Modules.{u, u} B S hS (D.space (F.obj j)).1 (D.space (F.obj j)).2),
      M.IsFinitePresentationOnSite → N.IsFinitePresentationOnSite →
      ∀ χ : (modulePullback B S hS (D.relativeMap (cT.π.app j))).obj M ⟶
          (modulePullback B S hS (D.relativeMap (cT.π.app j))).obj N,
        ∃ (k : J) (e : k ⟶ j) (ψ : (modulePullback B S hS (D.relativeMap (F.map e))).obj M ⟶
            (modulePullback B S hS (D.relativeMap (F.map e))).obj N),
          moduleHomRestrict M N (D.relativeMap (cT.π.app k)) (D.relativeMap (F.map e))
            (D.relativeMap (cT.π.app j)) (D.relativeMap_cone_comp F cT e) ψ = χ) ∧
    (∀ P : Modules.{u, u} B S hS (D.space cT.pt).1 (D.space cT.pt).2,
      P.IsFinitePresentationOnSite →
        ∃ (k : J) (Q : Modules.{u, u} B S hS (D.space (F.obj k)).1 (D.space (F.obj k)).2),
          Q.IsFinitePresentationOnSite ∧
            Nonempty (P ≅ (modulePullback B S hS (D.relativeMap (cT.π.app k))).obj Q)) := by
  let G := testBaseChangeSystem D.f F
  have hD : ∀ j, IsAlgebraicSpace B S hS (G.obj j) := fun j => (D.space (F.obj j)).2
  let cX := (baseChangeOver D.f ⋙ Over.forget D.X ⋙ ObjectProperty.ι _).mapCone cT
  have hX : IsAlgebraicSpace B S hS cX.pt := (D.space cT.pt).2
  obtain ⟨h₁, h₂, h₃⟩ :=
    finitePresentationModule_isColimit_of_isLimit B S hS hZ G hD cX hX hAff hQc hQs hc hL
  -- the identifications of the stage spaces of Stacks 07V7 with the base changes
  let κ : ∀ j, stageAlgebraicSpace B S hS G hD j ⟶ D.space (F.obj j) :=
    fun j => ObjectProperty.homMk (𝟙 _)
  let ι : ∀ j, D.space (F.obj j) ⟶ stageAlgebraicSpace B S hS G hD j :=
    fun j => ObjectProperty.homMk (𝟙 _)
  let κC : (⟨cX.pt, hX⟩ : AlgebraicSpaces B S hS) ⟶ D.space cT.pt := ObjectProperty.homMk (𝟙 _)
  let ιC : D.space cT.pt ⟶ (⟨cX.pt, hX⟩ : AlgebraicSpaces B S hS) := ObjectProperty.homMk (𝟙 _)
  have hκι : ∀ j, κ j ≫ ι j = 𝟙 _ := fun j => ObjectProperty.hom_ext _ (Category.comp_id _)
  have hικ : ∀ j, ι j ≫ κ j = 𝟙 _ := fun j => ObjectProperty.hom_ext _ (Category.comp_id _)
  have hκιC : κC ≫ ιC = 𝟙 _ := ObjectProperty.hom_ext _ (Category.comp_id _)
  have hικC : ιC ≫ κC = 𝟙 _ := ObjectProperty.hom_ext _ (Category.comp_id _)
  have hκi : ∀ j, IsIso (κ j) := fun j => ⟨ι j, hκι j, hικ j⟩
  have hκCi : IsIso κC := ⟨ιC, hκιC, hικC⟩
  have hcone : ∀ j, coneProjection B S hS G hD cX hX j ≫ κ j =
      κC ≫ D.relativeMap (cT.π.app j) := fun j =>
    ObjectProperty.hom_ext _ (by
      change cX.π.app j ≫ 𝟙 _ = 𝟙 _ ≫ (D.relativeMap (cT.π.app j)).hom
      rw [Category.comp_id, Category.id_comp]
      rfl)
  have htrans : ∀ {j k : J} (e : k ⟶ j),
      stageTransition B S hS G hD e ≫ κ j = κ k ≫ D.relativeMap (F.map e) :=
    fun {j k} e => ObjectProperty.hom_ext _ (by
      change G.map e ≫ 𝟙 _ = 𝟙 _ ≫ (D.relativeMap (F.map e)).hom
      rw [Category.comp_id, Category.id_comp]
      rfl)
  refine ⟨fun j M N hM hN φ ψ h => ?_, fun j M N hM hN χ => ?_, fun P hP => ?_⟩
  · -- faithfulness
    have hfaC := faithful_modulePullback_of_isIso κC
    have h' : (modulePullback B S hS (coneProjection B S hS G hD cX hX j)).map
          ((modulePullback B S hS (κ j)).map φ) =
        (modulePullback B S hS (coneProjection B S hS G hD cX hX j)).map
          ((modulePullback B S hS (κ j)).map ψ) := by
      apply map_map_eq_of_map_comp_eq B S hS
      rw [hcone j]
      exact map_comp_eq_of_map_map_eq B S hS _ _ (by rw [h])
    have hM' := isFinitePresentationOnSite_modulePullback B S hS (κ j) M hM
    have hN' := isFinitePresentationOnSite_modulePullback B S hS (κ j) N hN
    obtain ⟨k, e, hk⟩ := h₁ j _ _ hM' hN' _ _ h'
    refine ⟨k, e, ?_⟩
    have hk' := map_comp_eq_of_map_map_eq B S hS _ _ hk
    rw [htrans e] at hk'
    have hfa := faithful_modulePullback_of_isIso (κ k)
    exact (modulePullback B S hS (κ k)).map_injective (map_map_eq_of_map_comp_eq B S hS _ _ hk')
  · -- fullness
    have hκ : κC ≫ D.relativeMap (cT.π.app j) = coneProjection B S hS G hD cX hX j ≫ κ j :=
      (hcone j).symm
    let χ' := (pullbackComparison B S hS (coneProjection B S hS G hD cX hX j) (κ j)
        (coneProjection B S hS G hD cX hX j ≫ κ j) rfl M).inv ≫
      moduleHomRestrict M N κC (D.relativeMap (cT.π.app j))
        (coneProjection B S hS G hD cX hX j ≫ κ j) hκ χ ≫
      (pullbackComparison B S hS (coneProjection B S hS G hD cX hX j) (κ j)
        (coneProjection B S hS G hD cX hX j ≫ κ j) rfl N).hom
    have hM' := isFinitePresentationOnSite_modulePullback B S hS (κ j) M hM
    have hN' := isFinitePresentationOnSite_modulePullback B S hS (κ j) N hN
    obtain ⟨k, e, ψ', hψ'⟩ := h₂ j _ _ hM' hN' χ'
    have hι : ι k ≫ stageTransition B S hS G hD e ≫ κ j = D.relativeMap (F.map e) := by
      rw [htrans e, ← Category.assoc, hικ k, Category.id_comp]
    refine ⟨k, e, moduleHomRestrict M N (ι k) (stageTransition B S hS G hD e ≫ κ j)
      (D.relativeMap (F.map e)) hι
      ((pullbackComparison B S hS (stageTransition B S hS G hD e) (κ j)
          (stageTransition B S hS G hD e ≫ κ j) rfl M).hom ≫ ψ' ≫
        (pullbackComparison B S hS (stageTransition B S hS G hD e) (κ j)
          (stageTransition B S hS G hD e ≫ κ j) rfl N).inv), ?_⟩
    have hfaC := faithful_modulePullback_of_isIso κC
    apply moduleHomRestrict_injective κC (D.relativeMap (cT.π.app j))
      (coneProjection B S hS G hD cX hX j ≫ κ j) hκ
    rw [moduleHomRestrict_homRestrict, moduleHomRestrict_homRestrict]
    have hcp : (κC ≫ D.relativeMap (cT.π.app k)) ≫ ι k = coneProjection B S hS G hD cX hX k := by
      rw [← hcone k, Category.assoc, hκι k, Category.comp_id]
    rw [moduleHomRestrict_congr hcp,
      moduleHomRestrict_regroup (κ j) (coneProjection B S hS G hD cX hX k)
        (stageTransition B S hS G hD e) (coneProjection B S hS G hD cX hX j)
        (coneProjection_comp B S hS G hD cX hX e),
      hψ']
    simp only [χ', Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  · -- essential surjectivity
    obtain ⟨k, Q', hQ', ⟨α⟩⟩ := h₃ ((modulePullback B S hS κC).obj P)
      (isFinitePresentationOnSite_modulePullback B S hS κC P hP)
    have hπ : D.relativeMap (cT.π.app k) ≫ ι k = ιC ≫ coneProjection B S hS G hD cX hX k :=
      ObjectProperty.hom_ext _ (by
        change (D.relativeMap (cT.π.app k)).hom ≫ 𝟙 _ = 𝟙 _ ≫ cX.π.app k
        rw [Category.comp_id, Category.id_comp]
        rfl)
    exact ⟨k, (modulePullback B S hS (ι k)).obj Q',
      isFinitePresentationOnSite_modulePullback B S hS (ι k) Q' hQ',
      ⟨((modulePullbackIdIso B S hS (D.space cT.pt)).app P).symm ≪≫
        pullbackComparison B S hS ιC κC (𝟙 _) hικC P ≪≫
        (modulePullback B S hS ιC).mapIso α ≪≫
        (pullbackComparison B S hS ιC (coneProjection B S hS G hD cX hX k)
          (ιC ≫ coneProjection B S hS G hD cX hX k) rfl Q').symm ≪≫
        pullbackComparison B S hS (D.relativeMap (cT.π.app k)) (ι k)
          (ιC ≫ coneProjection B S hS G hD cX hX k) hπ Q'⟩⟩

end StageModules

end CoherentSituation

end AlgebraicGeometry.Space

end
