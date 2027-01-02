/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DisjointUnion/Derived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberQuasicoherence
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DisjointUnion.Modules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.PiEquivalence
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# The derived category of a disjoint union of algebraic spaces

Let `Z` be the disjoint union of a family `X i` of algebraic spaces over `S`, with injections
`j i : X i ⟶ Z`. Restriction to the summands identifies `D(𝒪_Z)` with `∏ i, D(𝒪_{X i})` and
`D_QCoh(𝒪_Z)` with `∏ i, D_QCoh(𝒪_{X i})`. Since each `j i` is étale, restriction is the derived
pullback `L(j i)^*`, so the equivalence is `K ↦ (L(j i)^* K)_i`.

## Main results

* `AlgebraicGeometry.Space.isEquivalence_pi'_etaleModulePullback_mapDerivedCategory`: the
  restrictions identify `D(𝒪_Z)` with `∏ i, D(𝒪_{X i})`, for any choice of models of the derived
  categories.
* `AlgebraicGeometry.Space.isEquivalence_pi'_smallEtaleDerivedModulePullback`: the same for the
  derived pullbacks `L(j i)^*`.
* `AlgebraicGeometry.Space.derivedQuasicoherent_iff_forall_derivedQuasicoherentPullback`: an object
  of `D(𝒪_Z)` lies in `D_QCoh(𝒪_Z)` if and only if each of its restrictions does.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] instAbelianModules

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {ι : Type u} {X : ι → AlgebraicSpaces B S hS} {Z : AlgebraicSpaces B S hS}
  {j : ∀ i, X i ⟶ Z}
  (hc : IsColimit (Cofan.mk ((algebraicSpacesToSheaf B S hS).obj Z)
    fun i ↦ (algebraicSpacesToSheaf B S hS).map (j i)))

/-- The derived category of a disjoint union, at any models of the derived categories: restriction
to the summands identifies `D(𝒪_Z)` with `∏ i, D(𝒪_{X i})`. -/
theorem isEquivalence_pi'_etaleModulePullback_mapDerivedCategory
    {_ : HasDerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)}
    {_ : ∀ i : ι, HasDerivedCategory (Modules.{u, u} B S hS (X i).1 (X i).2)} :
    (Functor.pi' fun i : ι ↦ (etaleModulePullback.{u, u} B S hS (j i)
      (isEtale_cofanInj_of_isColimit hc i)).mapDerivedCategory).IsEquivalence :=
  have := isEquivalence_pi'_etaleModulePullback_of_isColimit hc
  inferInstance

attribute [local instance] HasDerivedCategory.standard

include hc in
/-- The derived category of a disjoint union: the derived pullbacks along the injections identify
`D(𝒪_Z)` with `∏ i, D(𝒪_{X i})`. -/
theorem isEquivalence_pi'_smallEtaleDerivedModulePullback :
    (Functor.pi' (C := fun i : ι ↦ DerivedCategory (Modules.{u, u} B S hS (X i).1 (X i).2))
      fun i : ι ↦ smallEtaleDerivedModulePullback B S hS (j i)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (NatIso.pi' fun i ↦
    Functor.pi'CompEval _ i ≪≫
      (smallEtaleDerivedModulePullbackIsoEtale B S hS (j i)
        (isEtale_cofanInj_of_isColimit hc i)).symm ≪≫
      (Functor.pi'CompEval
        (C := fun i : ι ↦ DerivedCategory (Modules.{u, u} B S hS (X i).1 (X i).2))
        (fun i : ι ↦ smallEtaleDerivedModulePullback B S hS (j i)) i).symm)
    (isEquivalence_pi'_etaleModulePullback_mapDerivedCategory hc)

include hc in
/-- Quasi-coherence on a disjoint union is checked on the summands: an object of `D(𝒪_Z)` lies in
`D_QCoh(𝒪_Z)` if and only if each of its restrictions to the summands does. -/
theorem derivedQuasicoherent_iff_forall_derivedQuasicoherentPullback
    (K : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :
    DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))) K ↔
      ∀ i : ι,
        DerivedQuasicoherentPullback B S hS (j i) (isEtale_cofanInj_of_isColimit hc i) K := by
  refine ⟨fun h i ↦ derivedQuasicoherent_etaleModulePullback B S hS (j i) _ K h,
    fun h n ↦ ?_⟩
  have := QuasiCoherentDescent.isCoverDense_memberFunctor B S hS X j
    (isEtale_cofanInj_of_isColimit hc) (isEtaleCovering_cofanInj_of_isColimit hc)
  exact QuasiCoherentDescent.isQuasicoherentOnSite_of_forall_etaleModulePullback B S hS X j
    (isEtale_cofanInj_of_isColimit hc) _ fun i ↦
      (derivedQuasicoherentPullback_iff B S hS (j i) _ K).1 (h i) n

end AlgebraicGeometry.Space
