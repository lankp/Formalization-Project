/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffineDerivedCoheratorEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsTerminalChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TerminalAffineChartIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCoheratorInclusionAdjunction
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.SectionwiseHomology
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.SmallEtaleRestrictionFinalSections
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The derived coherator of an affine algebraic space

Let `Z` be an algebraic space whose small étale site has an affine terminal chart, as an affine
algebraic space has. Sections over this chart are exact on quasi-coherent modules and reflect
isomorphisms. So the derived coherator `RQ_Z` is computed by the coherator on complexes of
quasi-coherent modules, and the counit `D(ι) RQ_Z ⟶ id` is an isomorphism on `D_QCoh(𝒪_Z)`.

## Main definitions

* `AlgebraicGeometry.Space.chartEvaluation`, `AlgebraicGeometry.Space.chartDerivedEvaluation`: the
  sections and the derived sections over a chart.

## Main results

* `AlgebraicGeometry.Space.isIso_chartEvaluationEdge_app`: the map `H^q(U₀, M) ⟶ Γ(U₀, H^q M)` is an
  isomorphism for an affine chart `U₀` and `M` in `D_QCoh`.
* `AlgebraicGeometry.Space.isIso_spaceDerivedCoheratorUnit_app_of_isAffineSpace`: on an affine
  algebraic space, `RQ` is computed by the coherator on complexes of quasi-coherent modules.
* `AlgebraicGeometry.Space.isIso_spaceDerivedInclusionAdjunction_counit_app_of_isAffineSpace`: on an
  affine algebraic space, the counit is an isomorphism on `D_QCoh`.

## References

* [Stacks Project, Tag 08H0](https://stacks.math.columbia.edu/tag/08H0)
* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

-- These module-universe-polymorphic instances would be tried before the standard model and
-- stick at a universe constraint.
attribute [-instance] DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_hasDerivedCategory
  DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_isGrothendieckAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (Z : AlgebraicSpaces B S hS)
  {U₀ : SmallEtale B S hS Z.1} (hU₀ : IsTerminal U₀) (hU₀aff : IsAffineChart B S hS Z.1 U₀)

/-- The functor of sections over the chart `U₀`. -/
abbrev chartEvaluation (U₀ : SmallEtale B S hS Z.1) :
    Modules.{u, u} B S hS Z.1 Z.2 ⥤
      ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O).obj.obj (op U₀)) :=
  SheafOfModules.evaluation _ (op U₀)

/-- The objects of `D(𝒪_Z)` with quasi-coherent cohomology. -/
abbrev derivedQuasicoherentProperty :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
  DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)))

/-- The functor of sections over a chart is additive. -/
instance chartEvaluation_additive (U₀ : SmallEtale B S hS Z.1) :
    (chartEvaluation B S hS Z U₀).Additive :=
  DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.evaluation_additive _ _

/-- The functor of sections over a chart preserves finite limits. -/
instance chartEvaluation_preservesFiniteLimits (U₀ : SmallEtale B S hS Z.1) :
    PreservesFiniteLimits (chartEvaluation B S hS Z U₀) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _

/-! ### Sections over a terminal chart -/

include hU₀ in
/-- Morphisms from the structure sheaf to a module correspond to the sections of the module over a
terminal chart. -/
def unitHomEquivChartEvaluation (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (SheafOfModules.unit _ ⟶ M) ≃ M.val.obj (op U₀) :=
  M.unitHomEquiv.trans (Presheaf.sectionsEquivObjOfIsTerminal hU₀ _)

/-- The correspondence of morphisms from the structure sheaf with sections is natural in the module.
-/
lemma unitHomEquivChartEvaluation_comp {M N : Modules.{u, u} B S hS Z.1 Z.2}
    (f : SheafOfModules.unit _ ⟶ M) (p : M ⟶ N) :
    unitHomEquivChartEvaluation B S hS Z hU₀ N (f ≫ p) =
      p.val.app (op U₀) (unitHomEquivChartEvaluation B S hS Z hU₀ M f) :=
  rfl

/-- The structure sheaf as a quasi-coherent module. -/
abbrev unitQuasicoherentSheaf : QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2 :=
  ⟨SheafOfModules.unit _, SheafOfModules.isQuasicoherentOnSite_unit _⟩

include hU₀ in
/-- The counit of the coherator is an isomorphism on sections over a terminal chart. -/
lemma isIso_chartEvaluation_map_counit (N : Modules.{u, u} B S hS Z.1 Z.2) :
    IsIso ((chartEvaluation B S hS Z U₀).map
      ((spaceCoheratorAdjunction B S hS Z).counit.app N)) := by
  have hcomp : Function.Bijective (fun f : (quasicoherentSheavesι B S hS Z).obj
      (unitQuasicoherentSheaf B S hS Z) ⟶
      (quasicoherentSheavesι B S hS Z).obj ((spaceCoherator B S hS Z).obj N) =>
        f ≫ (spaceCoheratorAdjunction B S hS Z).counit.app N) := by
    have h1 : Function.Bijective (fun g : unitQuasicoherentSheaf B S hS Z ⟶
        (spaceCoherator B S hS Z).obj N =>
          (quasicoherentSheavesι B S hS Z).map g ≫
            (spaceCoheratorAdjunction B S hS Z).counit.app N) :=
      ((spaceCoheratorAdjunction B S hS Z).homEquiv _ _).symm.bijective
    have h2 : Function.Bijective (fun g : unitQuasicoherentSheaf B S hS Z ⟶
        (spaceCoherator B S hS Z).obj N => (quasicoherentSheavesι B S hS Z).map g) :=
      ⟨(quasicoherentSheavesι B S hS Z).map_injective,
        (quasicoherentSheavesι B S hS Z).map_surjective⟩
    exact (Function.Bijective.of_comp_iff _ h2).1 h1
  have key : ⇑((chartEvaluation B S hS Z U₀).map
      ((spaceCoheratorAdjunction B S hS Z).counit.app N)).hom =
      unitHomEquivChartEvaluation B S hS Z hU₀ N ∘
        (fun f => f ≫ (spaceCoheratorAdjunction B S hS Z).counit.app N) ∘
          (unitHomEquivChartEvaluation B S hS Z hU₀ _).symm := by
    funext x
    exact ((unitHomEquivChartEvaluation_comp B S hS Z hU₀ _ _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _))).symm
  rw [ConcreteCategory.isIso_iff_bijective, key]
  exact (Equiv.bijective _).comp (hcomp.comp (Equiv.bijective _))

/-! ### Exactness of the sections over an affine chart on quasi-coherent modules -/

include hU₀aff in
/-- An epimorphism of quasi-coherent modules is surjective on sections over an affine chart. -/
lemma preservesEpimorphisms_quasicoherentSheavesι_comp_chartEvaluation :
    (quasicoherentSheavesι B S hS Z ⋙ chartEvaluation B S hS Z U₀).PreservesEpimorphisms where
  preserves {M N} q _ := by
    have hk : (kernel ((quasicoherentSheavesι B S hS Z).map q)).IsQuasicoherentOnSite :=
      SheafOfModules.IsQuasicoherentOnSite.of_iso (PreservesKernel.iso _ q)
        (kernel q).property
    rw [ModuleCat.epi_iff_surjective]
    exact surjective_val_app_of_epi_of_kernel_isCartesian B S hS (X := Z)
      ((quasicoherentSheavesι B S hS Z).map q) inferInstance
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Z.1 Z.2 _ hk) U₀ hU₀aff

include hU₀aff in
/-- The functor of sections over an affine chart is exact on quasi-coherent modules. -/
lemma preservesFiniteColimits_quasicoherentSheavesι_comp_chartEvaluation :
    PreservesFiniteColimits (quasicoherentSheavesι B S hS Z ⋙ chartEvaluation B S hS Z U₀) := by
  have := preservesEpimorphisms_quasicoherentSheavesι_comp_chartEvaluation B S hS Z hU₀aff
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    (quasicoherentSheavesι B S hS Z ⋙ chartEvaluation B S hS Z U₀)
  have : HasFiniteCoproducts (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
    hasFiniteCoproducts_of_hasFiniteColimits _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- A morphism of quasi-coherent modules is an isomorphism if it is one on sections over a terminal
affine chart. -/
private lemma isIso_of_isIso_chartEvaluation_map (hU₀ : IsTerminal U₀)
    (hU₀aff : IsAffineChart B S hS Z.1 U₀) {M N : Modules.{u, u} B S hS Z.1 Z.2}
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) (f : M ⟶ N)
    (hf : IsIso ((chartEvaluation B S hS Z U₀).map f)) : IsIso f :=
  isIso_of_bijective_val_app_isTerminal B S hS Z hM hN _ hU₀ hU₀aff
    ((ConcreteCategory.isIso_iff_bijective _).1 hf)

include hU₀ hU₀aff in
/-- The functor of sections over a terminal affine chart reflects isomorphisms of quasi-coherent
modules. -/
lemma reflectsIsomorphisms_quasicoherentSheavesι_comp_chartEvaluation :
    (quasicoherentSheavesι B S hS Z ⋙ chartEvaluation B S hS Z U₀).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have := isIso_of_isIso_chartEvaluation_map B S hS Z hU₀ hU₀aff M.property N.property _ hf
    exact isIso_of_reflects_iso f (quasicoherentSheavesι B S hS Z)

/-! ### Derived sections over the chart -/

/-- The functor of sections over a chart has a right derived functor on the unbounded derived
category. -/
instance hasRightDerivedFunctor_chartEvaluation :
    ((chartEvaluation B S hS Z U₀).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasRightDerivedFunctor
        (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ)) :=
  DCAG.DerivedCoherator.hasRightDerivedFunctor_of_isGrothendieckAbelian.{u} _

/-- A complex that is isomorphic to one with quasi-coherent cohomology has quasi-coherent
cohomology. -/
lemma derivedCategoryB_quasicoherent_of_iso {M N : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)}
    (e : M ≅ N)
    (hM : derivedQuasicoherentProperty B S hS Z M) : derivedQuasicoherentProperty B S hS Z N :=
  fun n => SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e) (hM n)

/-- The derived sections `RΓ(U₀, -)` over the chart `U₀`. -/
abbrev chartDerivedEvaluation (U₀ : SmallEtale B S hS Z.1) :
    DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) ⥤
      DerivedCategory (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O).obj.obj (op U₀))) :=
  ((chartEvaluation B S hS Z U₀).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ))

/-- The map from the sections of a complex to its derived sections. -/
abbrev chartDerivedEvaluationUnit (U₀ : SmallEtale B S hS Z.1) :
    (chartEvaluation B S hS Z U₀).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ chartDerivedEvaluation B S hS Z U₀ :=
  ((chartEvaluation B S hS Z U₀).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ))

/-- The map `H^q(U₀, M) ⟶ Γ(U₀, H^q M)`, natural in `M`. -/
abbrev chartEvaluationEdge (U₀ : SmallEtale B S hS Z.1) (q : ℤ) :
    chartDerivedEvaluation B S hS Z U₀ ⋙ DerivedCategory.homologyFunctor _ q ⟶
      DerivedCategory.homologyFunctor _ q ⋙ chartEvaluation B S hS Z U₀ :=
  DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison
    (chartEvaluation B S hS Z U₀) (chartDerivedEvaluation B S hS Z U₀)
    (chartDerivedEvaluationUnit B S hS Z U₀) (exists_quasiIso_isKInjective_modules B S hS Z.1 Z.2) q

include hU₀aff in
open DCAG.Cohomology.HypercohomologyEdge in
/-- Let `I` be a K-injective complex with quasi-coherent cohomology. The cohomology of the sections
of `I` over an affine chart is the sections of the cohomology of `I`. -/
lemma isIso_homologyComparison_chartEvaluation_of_isKInjective
    (I : CochainComplex (Modules.{u, u} B S hS Z.1 Z.2) ℤ) (hI : I.IsKInjective)
    (hqc : ∀ m, (I.homology m).IsQuasicoherentOnSite) (q : ℤ) :
    IsIso (DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homologyComparison
      (chartEvaluation B S hS Z U₀) I q) := by
  obtain ⟨hex, hepi⟩ :=
    DCAG.Cohomology.HypercohomologyEdge.exact_and_epi_sections_of_acyclic_cover
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O) I hI
    (IsAffineChart B S hS Z.1) (hasEnoughObjects_isAffineChart B S hS Z.1)
    (fun V hV p hp m => isZero_rightDerived_evaluation_of_isAffineChart B S hS Z.1 Z.2
      _ (hqc m) V hV p hp) hU₀aff q
  have hex' : ((DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.cyclesHomologyShortComplex
      (chartEvaluation B S hS Z U₀) I q).map (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u})).Exact :=
    hex
  rw [ShortComplex.exact_map_iff_of_faithful] at hex'
  have hepi' : Epi
      (DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.cyclesHomologyShortComplex
        (chartEvaluation B S hS Z U₀) I q).g := by
    rw [ModuleCat.epi_iff_surjective]
    exact (AddCommGrpCat.epi_iff_surjective _).1 hepi
  exact HomologyComparison.isIso_homologyComparison_of_exact_of_epi _ I q hex' hepi'

include hU₀aff in
open DCAG.Cohomology.HypercohomologyEdge in
/-- The map `H^q(U₀, M) ⟶ Γ(U₀, H^q M)` is an isomorphism for an affine chart `U₀` and `M` in
`D_QCoh(𝒪_Z)`. -/
lemma isIso_chartEvaluationEdge_app (M : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (hM : derivedQuasicoherentProperty B S hS Z M) (q : ℤ) :
    IsIso ((chartEvaluationEdge B S hS Z U₀ q).app M) := by
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_modules B S hS Z.1 Z.2
    (DerivedCategory.Q.objPreimage M)
  have : IsIso (DerivedCategory.Q.map s) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) s hs
  let e : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I) ≅ M :=
    (DerivedCategory.quotientCompQhIso _).app I ≪≫ (asIso (DerivedCategory.Q.map s)).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso M
  have hqc : ∀ m, (I.homology m).IsQuasicoherentOnSite := fun m =>
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      (((DerivedCategory.homologyFunctor _ m).mapIso e).symm ≪≫
        (DerivedCategory.homologyFunctorFactorsh _ m).app _ ≪≫
        (HomotopyCategory.homologyFunctorFactors _ _ m).app I) (hM m)
  have := isIso_homologyComparison_chartEvaluation_of_isKInjective B S hS Z hU₀aff I hI hqc q
  exact (NatTrans.isIso_app_iff_of_iso (chartEvaluationEdge B S hS Z U₀ q) e).1
    (HomologyComparison.isIso_derivedHomologyComparison_app_of_isKInjective
      (chartEvaluation B S hS Z U₀) (chartDerivedEvaluation B S hS Z U₀)
      (chartDerivedEvaluationUnit B S hS Z U₀)
      (exists_quasiIso_isKInjective_modules B S hS Z.1 Z.2) q I hI)

/-! ### The affine case -/

include hU₀aff in
/-- The derived sections over an affine chart of a complex of quasi-coherent modules are its
sections. -/
lemma isIso_chartDerivedEvaluationUnit_app
    (K : HomotopyCategory (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ)) :
    IsIso ((chartDerivedEvaluationUnit B S hS Z U₀).app
      ((quasicoherentSheavesι B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) |>.obj K)) := by
  obtain ⟨K⟩ := K
  have := preservesFiniteColimits_quasicoherentSheavesι_comp_chartEvaluation B S hS Z hU₀aff
  change IsIso ((chartDerivedEvaluationUnit B S hS Z U₀).app
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
      (((quasicoherentSheavesι B S hS Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
  refine DCAG.DerivedCoherator.isIso_derivedUnit_of_isIso_derivedHomologyComparison
    (chartEvaluation B S hS Z U₀) (chartDerivedEvaluation B S hS Z U₀)
    (chartDerivedEvaluationUnit B S hS Z U₀) (exists_quasiIso_isKInjective_modules B S hS Z.1 Z.2)
    _ (fun q => ?_) (fun q => DCAG.DerivedCoherator.isIso_homologyComparison_of_comp_exact
      (quasicoherentSheavesι B S hS Z) (chartEvaluation B S hS Z U₀) K q)
  exact isIso_chartEvaluationEdge_app B S hS Z hU₀aff _
    (derivedCategoryB_quasicoherent_of_iso B S hS Z
      ((quasicoherentSheavesι B S hS Z).mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
      (derivedCategoryB_mapDerivedCategory_obj B S hS Z.1 Z.2 _)) q

include hU₀ hU₀aff in
/-- The functor `RΓ(U₀, -)`, for a terminal affine chart `U₀`, reflects isomorphisms of
`D_QCoh(𝒪_Z)`. -/
lemma isIso_of_isIso_chartDerivedEvaluation_map
    {M N : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)} (f : M ⟶ N)
    (hM : derivedQuasicoherentProperty B S hS Z M) (hN : derivedQuasicoherentProperty B S hS Z N)
    (hf : IsIso ((chartDerivedEvaluation B S hS Z U₀).map f)) : IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro q
  have := isIso_chartEvaluationEdge_app B S hS Z hU₀aff M hM q
  have := isIso_chartEvaluationEdge_app B S hS Z hU₀aff N hN q
  have : IsIso ((chartEvaluationEdge B S hS Z U₀ q).app M ≫
      (DerivedCategory.homologyFunctor _ q ⋙ chartEvaluation B S hS Z U₀).map f) := by
    rw [← (chartEvaluationEdge B S hS Z U₀ q).naturality f, Functor.comp_map]
    infer_instance
  have h' : IsIso ((DerivedCategory.homologyFunctor _ q ⋙ chartEvaluation B S hS Z U₀).map f) :=
    IsIso.of_isIso_comp_left ((chartEvaluationEdge B S hS Z U₀ q).app M) _
  have h : IsIso ((chartEvaluation B S hS Z U₀).map
      ((DerivedCategory.homologyFunctor _ q).map f)) := by
    simpa only [Functor.comp_map] using h'
  exact isIso_of_isIso_chartEvaluation_map B S hS Z hU₀ hU₀aff (hM q) (hN q) _ h

include hU₀ hU₀aff in
/-- Let `Z` have an affine terminal chart. On complexes of quasi-coherent modules, the derived
coherator is computed by the coherator. -/
theorem isIso_spaceDerivedCoheratorUnit_app_of_isTerminal
    (K : HomotopyCategory (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ)) :
    IsIso ((spaceDerivedCoheratorUnit B S hS Z).app
      ((quasicoherentSheavesι B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) |>.obj K)) := by
  have := preservesFiniteColimits_quasicoherentSheavesι_comp_chartEvaluation B S hS Z hU₀aff
  have := reflectsIsomorphisms_quasicoherentSheavesι_comp_chartEvaluation B S hS Z hU₀ hU₀aff
  exact DCAG.DerivedCoherator.isIso_comparison_of_derivedSections
    (quasicoherentSheavesι B S hS Z) (spaceCoheratorAdjunction B S hS Z)
    (spaceDerivedCoherator B S hS Z) (spaceDerivedCoheratorUnit B S hS Z)
    (chartEvaluation B S hS Z U₀) (chartDerivedEvaluation B S hS Z U₀)
    (chartDerivedEvaluationUnit B S hS Z U₀)
    (isIso_chartEvaluation_map_counit B S hS Z hU₀)
    (isIso_chartDerivedEvaluationUnit_app B S hS Z hU₀aff) K

include hU₀ hU₀aff in
/-- Let `Z` have an affine terminal chart. The counit of `D(ι) ⊣ RQ_Z` is an isomorphism on
`D_QCoh(𝒪_Z)`. -/
theorem isIso_spaceDerivedInclusionAdjunction_counit_app_of_isTerminal
    (M : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (hM : derivedQuasicoherentProperty B S hS Z M) :
    IsIso ((spaceDerivedInclusionAdjunction B S hS Z).counit.app M) := by
  have := preservesFiniteColimits_quasicoherentSheavesι_comp_chartEvaluation B S hS Z hU₀aff
  have := reflectsIsomorphisms_quasicoherentSheavesι_comp_chartEvaluation B S hS Z hU₀ hU₀aff
  exact DCAG.DerivedCoherator.isIso_inclusionDerivedAdjunction_counit_app_of_derivedSections
    (quasicoherentSheavesι B S hS Z) (spaceCoheratorAdjunction B S hS Z)
    (spaceDerivedCoherator B S hS Z) (spaceDerivedCoheratorUnit B S hS Z)
    (chartEvaluation B S hS Z U₀) (chartDerivedEvaluation B S hS Z U₀)
    (chartDerivedEvaluationUnit B S hS Z U₀)
    (isIso_chartEvaluation_map_counit B S hS Z hU₀)
    (isIso_chartDerivedEvaluationUnit_app B S hS Z hU₀aff)
    (derivedQuasicoherentProperty B S hS Z)
    (derivedCategoryB_mapDerivedCategory_obj B S hS Z.1 Z.2)
    (isIso_of_isIso_chartDerivedEvaluation_map B S hS Z hU₀ hU₀aff)
    M hM

/-- On an affine algebraic space, the derived coherator is computed by the coherator on complexes of
quasi-coherent modules. -/
theorem isIso_spaceDerivedCoheratorUnit_app_of_isAffineSpace (hZ : IsAffineSpace B S hS Z.1)
    (K : HomotopyCategory (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ)) :
    IsIso ((spaceDerivedCoheratorUnit B S hS Z).app
      ((quasicoherentSheavesι B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) |>.obj K)) := by
  obtain ⟨U₀, ⟨hU₀⟩, hU₀aff⟩ := exists_isTerminal_isAffine_chart B S hS Z hZ
  exact isIso_spaceDerivedCoheratorUnit_app_of_isTerminal B S hS Z hU₀ hU₀aff K

/-- On an affine algebraic space, the counit of `D(ι) ⊣ RQ_Z` is an isomorphism on `D_QCoh(𝒪_Z)`. -/
theorem isIso_spaceDerivedInclusionAdjunction_counit_app_of_isAffineSpace
    (hZ : IsAffineSpace B S hS Z.1) (M : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (hM : derivedQuasicoherentProperty B S hS Z M) :
    IsIso ((spaceDerivedInclusionAdjunction B S hS Z).counit.app M) := by
  obtain ⟨U₀, ⟨hU₀⟩, hU₀aff⟩ := exists_isTerminal_isAffine_chart B S hS Z hZ
  exact isIso_spaceDerivedInclusionAdjunction_counit_app_of_isTerminal B S hS Z hU₀ hU₀aff M hM

end AlgebraicGeometry.Space

end
