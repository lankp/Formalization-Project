/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Modules on an algebraic space and jointly surjective families of étale morphisms

Let `φ i : U i ⟶ X` be étale morphisms of algebraic spaces whose images cover `|X|`.  A module on
`X` is zero, or quasi-coherent, or (for `X` locally Noetherian and the module quasi-coherent)
coherent, as soon as its restrictions to all `U i` are.  AxiomMath has these statements for one
surjective étale morphism.  The family may be indexed by a type of any universe.

## Main results

* `AlgebraicGeometry.Space.coversTop_affineCharts_of_forall_mem_range`: the affine étale charts of
  the `U i` cover the final object of the small étale site of `X`.
* `AlgebraicGeometry.Space.isZero_of_forall_isZero_etaleModulePullback_of_forall_mem_range`
* `AlgebraicGeometry.Space.isIso_of_forall_isIso_etaleModulePullback_map`
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_forall_etaleModulePullback`
* `AlgebraicGeometry.Space.isCoherent_of_forall_isCoherent_etaleModulePullback`

## References

* [Stacks] The Stacks Project, Tags 03H4, 03M0 and 07UB.

## Tags

algebraic space, étale covering, quasi-coherent module, coherent module
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  {ι : Type v} {U : ι → AlgebraicSpaces B S hS} {φ : ∀ i, U i ⟶ X}

/-- If étale morphisms `φ i : U i ⟶ X` cover `|X|`, then the affine étale charts of the `U i`,
composed with the `φ i`, cover the final object of the small étale site of `X`. -/
theorem coversTop_affineCharts_of_forall_mem_range (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (U i).1 (φ i).hom)) :
    (SmallEtale.topology B S hS X.1).CoversTop
      fun W : {W : SmallEtale B S hS X.1 // ∃ i, ∃ A : SmallEtale B S hS (U i).1,
        IsAffine (chartScheme A) ∧ (smallEtalePostcomp B S hS (φ i) (hφ i)).obj A = W} ↦ W.1 := by
  refine SmallEtale.coversTop_of_forall_mem_range B S hS fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcov x
  obtain ⟨W, b, hW, hb, w, rfl⟩ := exists_affine_etale_chart_at_point B S hS (U i).1 (U i).2 y
  let A : SmallEtale B S hS (U i).1 := ⟨CostructuredArrow.mk b, hb⟩
  exact ⟨⟨_, i, A, hW, rfl⟩, w, pointsMap_comp_apply B S hS b (φ i).hom w⟩

/-- A module on `X` is zero if its restrictions along étale morphisms that cover `|X|` are zero. -/
theorem isZero_of_forall_isZero_etaleModulePullback_of_forall_mem_range
    (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (U i).1 (φ i).hom))
    (M : Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ i, IsZero ((etaleModulePullback.{u, u} B S hS (φ i) (hφ i)).obj M)) : IsZero M := by
  rw [SheafOfModules.isZero_iff_forall_isZero_obj]
  intro V
  suffices hAb : IsZero (((SheafOfModules.toSheaf _).obj M).obj.obj (op V)) from
    ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.isZero_iff_subsingleton.1 hAb)
  refine CategoryTheory.Sheaf.isZero_obj_of_mem_of_forall_isZero ((SheafOfModules.toSheaf _).obj M)
    (coversTop_affineCharts_of_forall_mem_range hφ hcov V) fun W g hg ↦ ?_
  obtain ⟨⟨_, i, A, _, rfl⟩, ⟨a⟩⟩ := hg
  -- the chart `W` of `X` is a chart `A'` of `U i`, over which `M` has no non-zero section
  let A' := ((SmallEtale.postcompOverInverse B S hS (φ i) (hφ i) A).obj (Over.mk a)).left
  let e : (smallEtalePostcomp B S hS (φ i) (hφ i)).obj A' ≅ W :=
    (Over.forget _).mapIso ((SmallEtale.postcompOverCounitIso B S hS (φ i) (hφ i) A).app
      (Over.mk a))
  have h₀ : IsZero (((SheafOfModules.toSheaf _).obj M).obj.obj
      (op ((smallEtalePostcomp B S hS (φ i) (hφ i)).obj A'))) :=
    AddCommGrpCat.isZero_iff_subsingleton.2 (ModuleCat.isZero_iff_subsingleton.1
      ((SheafOfModules.isZero_iff_forall_isZero_obj _ _).1 (h i) A'))
  exact h₀.of_iso (((SheafOfModules.toSheaf _).obj M).obj.mapIso e.op)

section Morphisms

attribute [local instance 5000] SheafOfModules.instAbelian

/-- A morphism that exact functors `F i` send to isomorphisms is an isomorphism, if an object is
zero as soon as its images under all `F i` are: this holds for its kernel and its cokernel. -/
private theorem isIso_of_forall_isIso_map {C : Type*} [Category* C] [Abelian C] {D : ι → Type*}
    [∀ i, Category* (D i)] [∀ i, Abelian (D i)] (F : ∀ i, C ⥤ D i)
    [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (hF : ∀ M, (∀ i, IsZero ((F i).obj M)) → IsZero M) {M N : C} (f : M ⟶ N)
    (h : ∀ i, IsIso ((F i).map f)) : IsIso f := by
  have : Mono f := (Preadditive.mono_iff_isZero_kernel f).2 (hF _ fun i ↦
    ((Preadditive.mono_iff_isZero_kernel _).1 inferInstance).of_iso (PreservesKernel.iso (F i) f))
  have : Epi f := (Preadditive.epi_iff_isZero_cokernel f).2 (hF _ fun i ↦
    ((Preadditive.epi_iff_isZero_cokernel _).1 inferInstance).of_iso
      (PreservesCokernel.iso (F i) f))
  exact isIso_of_mono_of_epi f

/-- A morphism of modules on `X` is an isomorphism if its restrictions along étale morphisms that
cover `|X|` are isomorphisms. -/
theorem isIso_of_forall_isIso_etaleModulePullback_map (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (U i).1 (φ i).hom))
    {M N : Modules.{u, u} B S hS X.1 X.2} (f : M ⟶ N)
    (h : ∀ i, IsIso ((etaleModulePullback.{u, u} B S hS (φ i) (hφ i)).map f)) : IsIso f :=
  have (i : ι) := preservesFiniteLimits_etaleModulePullback B S hS (φ i) (hφ i)
  have (i : ι) := preservesFiniteColimits_etaleModulePullback B S hS (φ i) (hφ i)
  isIso_of_forall_isIso_map (fun i ↦ etaleModulePullback.{u, u} B S hS (φ i) (hφ i))
    (isZero_of_forall_isZero_etaleModulePullback_of_forall_mem_range hφ hcov) f h

end Morphisms

/-- A module on `X` is quasi-coherent if its restrictions along étale morphisms that cover `|X|`
are quasi-coherent (Stacks, Tag 03M0). -/
theorem isQuasicoherentOnSite_of_forall_etaleModulePullback (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (U i).1 (φ i).hom))
    (M : Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ i, ((etaleModulePullback.{u, u} B S hS (φ i) (hφ i)).obj M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite := by
  choose I Z hZ hpres using fun i ↦
    (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation _).1 (h i)
  refine (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation M).2
    ⟨{W : (smallEtaleRingedSite B S hS X.1 X.2).C // (M.over W).HasGlobalPresentation},
      fun W ↦ W.1, SmallEtale.coversTop_of_forall_mem_range B S hS fun x ↦ ?_, fun W ↦ W.2⟩
  obtain ⟨i, y, rfl⟩ := hcov x
  obtain ⟨j, w, rfl⟩ := SmallEtale.exists_mem_range_of_coversTop B S hS (U i).2 (hZ i) y
  exact ⟨⟨_, (hasGlobalPresentation_over_postcomp_iff B S hS (φ i) (hφ i) M (Z i j)).1
    (hpres i j)⟩, w, pointsMap_comp_apply B S hS (Z i j).1.hom (φ i).hom w⟩

/-- A quasi-coherent module on a locally Noetherian algebraic space `X` is coherent if its
restrictions along étale morphisms that cover `|X|` are coherent (Stacks, Tag 07UB). -/
theorem isCoherent_of_forall_isCoherent_etaleModulePullback
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (U i).1 (φ i).hom))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (h : ∀ i, IsCoherent B S hS (U i).1 (U i).2
      ((etaleModulePullback.{u, u} B S hS (φ i) (hφ i)).obj M)) :
    IsCoherent B S hS X.1 X.2 M := by
  have : Fact (HasEtaleLocalProperty B S hS X.1
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hX⟩
  refine (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2 M).2
    ⟨hM, isFiniteType_of_coversTop_of_moduleFinite B S hS X.1 X.2 M
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 M hM) _
      (coversTop_affineCharts_of_forall_mem_range hφ hcov) ?_ ?_⟩
  · rintro ⟨_, i, A, hA, rfl⟩
    exact hA
  · rintro ⟨_, i, A, hA, rfl⟩
    exact moduleFinite_sections_of_isCoherent B S hS _ _ _ (h i) hA

end AlgebraicGeometry.Space
