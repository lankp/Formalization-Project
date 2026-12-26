/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexModelIndependence
public import StacksFrontier.AlgebraicGeometry.Spaces.DualizingComplexEtaleCharts
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentDerivedSquare
public import StacksFrontier.Homology.DerivedCategory.Bridge.Basic

/-!
# Dualizing complexes on a scheme and on its small étale site

Let `T` be an object of the big fppf site whose scheme `T₀` is locally Noetherian.  Under the
equivalence `D_QCoh(𝒪_{T₀}) ≌ D_QCoh(𝒪_{h_T})` of [Stacks, Tag 071Q], the dualizing complexes of the
scheme `T₀` ([Stacks, Tag 0A87]) correspond to those of the algebraic space `h_T`
([Stacks, Tag 0E4X]).

## Main results

* `AlgebraicGeometry.Space.isDualizingOnRepresented_equivalence_functor_iff`.

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0E4X](https://stacks.math.columbia.edu/tag/0E4X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The equivalence `D_QCoh(𝒪_{T₀}) ≌ D_QCoh(𝒪_{h_T})` of [Stacks, Tag 071Q] is `M ↦ ε^*M`, for the
associated-module functor `ε^*`. -/
def representedDualityFunctorObjIso
    (M : @Stacks.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T)
      (Scheme.Modules.hasDerivedCategory _)) :
    ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj ≅
      (representedDerivedAssociatedModule B S hS T).obj
        ((StacksDraft.DerivedModel.schemeModulesComparison
          ((BigFppfOver.toScheme B S hS).obj T)).inverse.obj M.obj) :=
  let F := representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T
  let i : F ≅ representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T) :=
    representedZariskiModulePullbackAssociatedModuleIsoRepresentedZariskiModuleAdjunction B S hS T
  have : F.Additive := inferInstance
  have := Functor.additive_of_iso i
  have := preservesFiniteLimits_of_natIso i
  have := preservesFiniteColimits_of_natIso i
  (representedQuasicoherentDerivedEquivalenceFunctorCompιIso T).app M ≪≫
    (representedZariskiDerivedPullbackIso B S hS T ≪≫
      Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ i).app _

/-- An object `M` of `D_QCoh(𝒪_{T₀})` is a dualizing complex on the locally Noetherian scheme `T₀`
if and only if the corresponding object of `D_QCoh(𝒪_{h_T})` is a dualizing complex on `h_T`. -/
theorem isDualizingOnRepresented_equivalence_functor_iff
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (M : @Stacks.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T)
      (Scheme.Modules.hasDerivedCategory _)) :
    IsDualizingOnRepresented B S hS T
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj ↔
      @Stacks.Duality.IsDualizingComplex _ _ (Scheme.Modules.hasDerivedCategory _) M.obj := by
  let T₀ := (BigFppfOver.toScheme B S hS).obj T
  let std := HasDerivedCategory.standard T₀.Modules
  let sml := Scheme.Modules.hasDerivedCategory T₀
  let N := (StacksDraft.DerivedModel.schemeModulesComparison T₀).inverse.obj M.obj
  have h : @Stacks.Duality.IsDualizingComplex T₀ _ sml M.obj ↔
      @Stacks.Duality.IsDualizingComplex T₀ _ std N := by
    rw [← Stacks.Duality.isDualizingComplex_modelEquiv_iff std sml N]
    let e := (Scheme.Modules.schemeModulesComparisonFunctorIso T₀).symm.app N ≪≫
      (StacksDraft.DerivedModel.schemeModulesComparison T₀).counitIso.app M.obj
    exact ⟨@Stacks.Duality.isDualizingComplex_of_iso _ _ sml _ _ e.symm,
      @Stacks.Duality.isDualizingComplex_of_iso _ _ sml _ _ e⟩
  have hN (i : ℤ) :
      ((@DerivedCategory.homologyFunctor T₀.Modules _ _ std i).obj N).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((StacksDraft.DerivedModel.grothendieckModelEquivHomologyIso T₀.Modules i).symm.app N ≪≫
        (@DerivedCategory.homologyFunctor T₀.Modules _ _ sml i).mapIso
          ((StacksDraft.DerivedModel.schemeModulesComparison T₀).counitIso.app M.obj)).symm
      (M.property i)
  rw [h]
  constructor
  · rintro ⟨ω, hω, ⟨e⟩⟩
    obtain ⟨i⟩ := nonempty_iso_of_representedDerivedAssociatedModule_iso B S hS T ω N
      (@Stacks.Duality.isQuasicoherent_homology_of_isDualizingComplex _ _ std _ hω) hN
      (e.symm ≪≫ representedDualityFunctorObjIso T M)
    exact @Stacks.Duality.isDualizingComplex_of_iso _ _ std _ _ i hω
  · exact fun hω ↦ ⟨N, hω, ⟨representedDualityFunctorObjIso T M⟩⟩

end AlgebraicGeometry.Space
