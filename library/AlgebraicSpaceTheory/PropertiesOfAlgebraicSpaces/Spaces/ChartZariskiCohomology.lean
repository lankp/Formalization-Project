/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartZariskiCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleDirectImage
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.HigherDirectImage.PushforwardVanishingOnACover
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses

/-!
# Étale and Zariski cohomology of a quasi-coherent module on a chart

Let `A` be an étale chart of an algebraic space `X` and `T` its scheme. The open subschemes of `T`
are charts of `X`, so every sheaf on the small étale site of `X` restricts to one on the Zariski
site of `T`.

## Main definitions

* `AlgebraicGeometry.Space.chartZariskiPushforward`: this restriction for abelian sheaves.

## Main results

* `AlgebraicGeometry.Space.isZero_rightDerived_chartZariskiPushforward`: the higher derived functors
  of the restriction are zero on quasi-coherent modules.
* `AlgebraicGeometry.Space.isZero_rightDerived_evaluation_of_isZero_hgroup`: if the Zariski
  cohomology of the restriction of a quasi-coherent module to `T` is zero in degree `q > 0`, then so
  is its étale cohomology on `A`.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (A : SmallEtale B S hS X.1)

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] enoughInjectives_sheaf_smallEtale SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective

/-- Abelian sheaves on the small étale site have `Ext` groups in the universe of the morphisms of
the site. -/
local instance (priority := 5000) hasExt_sheaf_smallEtale_morphismUniverse :
    HasExt.{u} (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
  have : IsGrothendieckAbelian.{u} (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} _ _
  inferInstance

/-- Abelian sheaves on the small étale site have `Ext` groups in the universe of the objects of the
site. -/
local instance (priority := 5000) hasExt_sheaf_smallEtale_objectUniverse :
    HasExt.{u + 1} (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
  HasExt.standard _

/-- Abelian sheaves have enough injectives, for the topology as a component of the small étale
ringed site. -/
local instance enoughInjectives_sheaf_smallEtaleRingedSite_chart :
    EnoughInjectives (Sheaf (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}) :=
  enoughInjectives_sheaf_smallEtale B S hS X.1

/-- The `Ext` groups in the universe of the objects, for the topology as a component of the small
étale ringed site. -/
local instance hasExt_sheaf_smallEtaleRingedSite_chart :
    HasExt.{u + 1} (Sheaf (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}) :=
  HasExt.standard _

/-- The category of `𝒪_X`-modules has enough injectives. -/
local instance (priority := 5000) enoughInjectives_modules_chart :
    EnoughInjectives (Modules.{u, u} B S hS X.1 X.2) :=
  enoughInjectives_modules B S hS X.1 X.2

/-- Modules have `Ext` groups in the universe of the objects of the site. -/
local instance hasExt_modules_chart : HasExt.{u + 1} (Modules.{u, u} B S hS X.1 X.2) :=
  HasExt.standard _

/-- The restriction of abelian sheaves on the small étale site of `X` to the Zariski site of the
scheme of a chart. -/
abbrev chartZariskiPushforward :
    Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology (chartScheme A)) AddCommGrpCat.{u} :=
  (chartComparisonFunctor B S hS X A).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology (chartScheme A)) (SmallEtale.topology B S hS X.1)

/-- An affine open subscheme of a chart is an affine chart. -/
theorem isAffineChart_openChartOfComparison {W : (chartScheme A).Opens}
    (hW : IsAffineOpen W) : IsAffineChart B S hS X.1 (openChartOfComparison B S hS X A W) :=
  hW

/-- The vanishing of the cohomology of an abelian sheaf does not depend on the universe of the `Ext`
groups. -/
theorem isZero_sheafH'_iff_univ {C : Type*} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u})] (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ)
    (V : C) : IsZero (Sheaf.H'.{u} F n V) ↔ IsZero (Sheaf.H'.{u + 1} F n V) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton]
  exact Equiv.subsingleton_congr
    (CategoryTheory.Abelian.Ext.chgUnivAddEquiv.{u, u + 1}).toEquiv

/-- The higher derived functors of the restriction to the Zariski site of a chart are zero on
quasi-coherent modules. -/
theorem isZero_rightDerived_chartZariskiPushforward (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (q : ℕ) (hq : 0 < q) :
    IsZero (((chartZariskiPushforward B S hS X A).rightDerived q).obj
      ((SheafOfModules.toSheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O))).obj M)) := by
  refine DCAG.Cohomology.HigherDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve
    (chartComparisonFunctor B S hS X A) q _ (fun V ↦ ?_)
  refine ⟨fun W (_ : W ⟶ V) ↦ IsAffineOpen W, ?_, fun W g hW ↦ ?_⟩
  · intro x hx
    obtain ⟨W, hW, hxW, hWV⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens (chartScheme A)) hx
    exact ⟨W, homOfLE hWV, ⟨W, 𝟙 W, homOfLE hWV, hW, Category.id_comp _⟩, hxW⟩
  · refine IsZero.of_iso ?_
      (DCAG.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
        (SmallEtale.topology B S hS X.1) _ q _).symm
    exact (isZero_sheafH'_iff_univ (J := SmallEtale.topology B S hS X.1) _ _ _).2
      (isZero_sheafCohomology_of_isAffineChart B S hS X.1 X.2 M hM _
        (isAffineChart_openChartOfComparison B S hS X A hW) q hq)

/-- Let `W` be an open subscheme of the scheme of a chart and `M` a quasi-coherent module. If the
Zariski cohomology of `M` on `W` is zero in degree `q > 0`, then so is the cohomology of the abelian
sheaf `M` on the chart `W`. -/
theorem isZero_sheafH'_openChartOfComparison_of_isZero_hgroup
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (W : (chartScheme A).Opens) (q : ℕ) (_hq : 0 < q)
    (h : IsZero (Hgroup (chartScheme A).ringCatSheaf W q
      ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M))) :
    IsZero (Sheaf.H'.{u + 1} ((SheafOfModules.toSheaf
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))).obj M) q
        (openChartOfComparison B S hS X A W)) := by
  let F : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u} := (SheafOfModules.toSheaf
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))).obj M
  have := DCAG.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous
    (Opens.grothendieckTopology (chartScheme A)) (SmallEtale.topology B S hS X.1)
    (chartComparisonFunctor B S hS X A)
  have hF : ∀ q', 1 ≤ q' → q' ≤ q →
      IsZero (((chartZariskiPushforward B S hS X A).rightDerived q').obj F) :=
    fun q' hq' _ ↦ isZero_rightDerived_chartZariskiPushforward B S hS X A M hM q' hq'
  have h₁ : IsZero (Sheaf.H'.{u} ((chartZariskiPushforward B S hS X A).obj F) q W) :=
    h.of_iso (DCAG.Cohomology.ModuleComparison.rightDerivedSectionsIsoCohomologyPresheaf
      (Opens.grothendieckTopology (chartScheme A)) (chartScheme A).ringCatSheaf W q
      ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M)).symm
  have h₂ : IsZero (Sheaf.H'.{u} F q (openChartOfComparison B S hS X A W)) := by
    refine IsZero.of_iso ?_
      (DCAG.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
        (SmallEtale.topology B S hS X.1) F q _)
    refine IsZero.of_iso ?_ (DCAG.Cohomology.BiggerSite.rightDerivedSectionsCollapseIso
      (Opens.grothendieckTopology (chartScheme A)) (SmallEtale.topology B S hS X.1)
      (chartComparisonFunctor B S hS X A) F W q hF).symm
    exact h₁.of_iso (DCAG.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
      (Opens.grothendieckTopology (chartScheme A)) _ q W).symm
  exact (isZero_sheafH'_iff_univ (J := SmallEtale.topology B S hS X.1) F q _).1 h₂

/-- If the cohomology of the abelian sheaf of a module on `V` is zero in degree `q > 0`, then so is
the derived functor of the sections over `V`. -/
private theorem isZero_rightDerived_evaluation_of_isZero_sheafH'
    (M : Modules.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS X.1) (q : ℕ) (hq : 0 < q)
    (h : IsZero (Sheaf.H'.{u + 1} ((SheafOfModules.toSheaf
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))).obj M) q
        V)) :
    IsZero (((SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
        (op V)).rightDerived q).obj M) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by lia⟩
  exact ModuleCat.isZero_iff_subsingleton.2
    (DCAG.Cohomology.ObjectSections.subsingleton_rightDerived_evaluation
      (smallEtaleRingedSite B S hS X.1 X.2).J
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) M V n h)

/-- Let `A` be an étale chart with scheme `T` and `M` a quasi-coherent module on `X`. If the Zariski
cohomology of the restriction of `M` to `T` is zero in degree `q > 0`, then so is the cohomology of
`M` on `A`. -/
theorem isZero_rightDerived_evaluation_of_isZero_hgroup (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (q : ℕ) (hq : 0 < q)
    (h : IsZero (Hgroup (chartScheme A).ringCatSheaf ⊤ q
      ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M))) :
    IsZero (((SheafOfModules.evaluation
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
        (op A)).rightDerived q).obj M) := by
  have h₃ := (isZero_sheafH'_openChartOfComparison_of_isZero_hgroup B S hS X A M hM ⊤ q hq
    h).of_iso ((Sheaf.cohomologyPresheaf.{u + 1} ((SheafOfModules.toSheaf
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))).obj M)
        q).mapIso (openChartOfComparisonTopIso B S hS X A).op)
  exact isZero_rightDerived_evaluation_of_isZero_sheafH' B S hS X M A q hq h₃

end AlgebraicGeometry.Space
