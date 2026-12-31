/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTensorInstances
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimit
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtension
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallToposPushforward
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModuleEssentialImage
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections

/-!
# Extending coherent modules and isomorphisms from an open subspace

Let `j : U ⟶ X` be an open immersion into a Noetherian algebraic space.  A coherent module on `U` is
the restriction of a coherent module on `X`.  Let `N` and `L` be coherent modules on `X` whose
restrictions to `U` are isomorphic.  Then there are a coherent module `M` on `X` and morphisms
`M ⟶ N` and `M ⟶ L` whose kernels and cokernels are supported in the complement of `U`: extend the
graph of the isomorphism to a coherent submodule of `N ⊞ L`.

## Main results

* `DCAG.AlgebraicSpace.exists_isCoherent_nonempty_etaleModulePullback_iso`: the extension of
  a coherent module.
* `DCAG.AlgebraicSpace.supportedModules_kernel_and_cokernel_of_isIso`: a morphism of modules
  that is an isomorphism over `U` has kernel and cokernel supported in the complement of `U`.
* `DCAG.AlgebraicSpace.exists_isCoherent_hom_hom_of_etaleModulePullback_iso`: the extension
  of the graph.

## References

* [Lan26m], the proof of Lemma 3.10 (`lem:triangulated-generic-pushforward`)
* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)

## Tags

coherent module, extension, open subspace, support
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U X : AlgebraicSpaces B S hS}
  (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)

include hX in
/-- A coherent submodule of the restriction to an open subspace of a quasi-coherent module on a
Noetherian algebraic space is the restriction of a coherent submodule. -/
theorem exists_isCoherent_subobject_etaleModulePullback_iso
    (F : Space.Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    {G : Space.Modules.{u, u} B S hS U.1 U.2}
    (hG : IsCoherent B S hS U.1 U.2 G) (g : G ⟶ (etaleModulePullback B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).obj F) [Mono g] :
    ∃ (M : Space.Modules.{u, u} B S hS X.1 X.2) (m : M ⟶ F) (_ : Mono m)
      (e : (etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj M ≅ G),
      IsCoherent B S hS X.1 X.2 M ∧ (etaleModulePullback B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).map m = e.hom ≫ g := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have hG' := isCoherent_of_iso B S hS U.2 (Subobject.underlyingIso g).symm hG
  have := hG'.toIsQuasicoherentOnSite
  have := hG'.toIsCoherentOnSite
  obtain ⟨M, hM, hM', e, he⟩ := exists_finiteTypeQuasicoherentSubobject_extension B S hS
    j hj hX.1 hX.2.1 (isNoetherianSpace_of_isOpenImmersion hX j hj).1 F
    (Subobject.mk g)
  refine ⟨M, M.arrow, inferInstance, e ≪≫ Subobject.underlyingIso g, ?_, ?_⟩
  · exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2 _).2
      ⟨hM, DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteType _ hM'⟩
  · rw [he, Iso.trans_hom, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

include hX in
/-- A coherent module on an open subspace of a Noetherian algebraic space `X` is the restriction of
a coherent module on `X`. -/
theorem exists_isCoherent_nonempty_etaleModulePullback_iso
    {G : Space.Modules.{u, u} B S hS U.1 U.2} (hG : IsCoherent B S hS U.1 U.2 G) :
    ∃ M : Space.Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 M ∧
      Nonempty ((etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj M ≅
        G) := by
  have := isIso_modulePullbackAdjunction_counit_of_isOpenImmersion B S hS j hj G
  let g := inv ((modulePullbackAdjunction B S hS j).counit.app G) ≫
    (modulePullbackIsoEtaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).hom.app _
  have : IsIso g := IsIso.comp_isIso' inferInstance (NatIso.hom_app_isIso _ _)
  have : Mono g := IsIso.mono_of_iso g
  obtain ⟨M, -, -, e, hM, -⟩ := exists_isCoherent_subobject_etaleModulePullback_iso hX j hj
    ((modulePushforward B S hS j).obj G)
    (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS j
      (isQuasiCompact_of_isImmersion_of_isNoetherian B S hS X.2 U.2 hX j.hom
        (isImmersion_of_isOpenImmersion B S hS hj))
      (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj) G
      hG.toIsQuasicoherentOnSite) hG g
  exact ⟨M, hM, ⟨e⟩⟩

/-- Let `j : U ⟶ X` be an étale morphism of algebraic spaces.  If the restriction to `U` of a
morphism of modules on `X` is an isomorphism, its kernel and its cokernel are supported in the
complement of the image of `|U|`. -/
theorem supportedModules_kernel_and_cokernel_of_isIso (j : U ⟶ X) (hj : IsEtale B S hS j.hom)
    {M N : Space.Modules.{u, u} B S hS X.1 X.2} (a : M ⟶ N)
    (ha : IsIso ((etaleModulePullback B S hS j hj).map a)) :
    supportedModules B S hS X (Set.range (ptsMap j))ᶜ (kernel a) ∧
      supportedModules B S hS X (Set.range (ptsMap j))ᶜ (cokernel a) := by
  have key (K : Space.Modules.{u, u} B S hS X.1 X.2)
      (hK : IsZero ((etaleModulePullback B S hS j hj).obj K)) :
      supportedModules B S hS X (Set.range (ptsMap j))ᶜ K := by
    rintro x hx ⟨y, rfl⟩
    have hy := (supportOfSheaf_toSheaf_etaleModulePullback.{u, u} B S hS j hj K).ge hx
    exact ((supportOfSheaf_eq_empty_iff_isZero.{u, u} B S hS U _).2 hK).le hy
  let P := etaleModulePullback.{u, u} B S hS j hj
  have : P.Additive := etaleModulePullback_additive B S hS j hj
  have : PreservesFiniteLimits P := preservesFiniteLimits_etaleModulePullback B S hS j hj
  have : PreservesFiniteColimits P := preservesFiniteColimits_etaleModulePullback B S hS j hj
  have : IsIso (P.map a) := ha
  have h := DCAG.DerivedQCoh.isZero_map_kernel_cokernel_of_isIso P a
  exact ⟨key _ h.1, key _ h.2⟩

include hX in
/-- Let `j : U ⟶ X` be an open immersion into a Noetherian algebraic space and let `N` and `L` be
coherent modules on `X` with isomorphic restrictions to `U`.  Then there are a coherent module `M`
and morphisms `M ⟶ N` and `M ⟶ L` whose kernels and cokernels are supported in the complement of
`|U|`. -/
theorem exists_isCoherent_hom_hom_of_etaleModulePullback_iso
    {N L : Space.Modules.{u, u} B S hS X.1 X.2} (hN : IsCoherent B S hS X.1 X.2 N)
    (hL : IsCoherent B S hS X.1 X.2 L)
    (e : (etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj N ≅
      (etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj L) :
    ∃ (M : Space.Modules.{u, u} B S hS X.1 X.2) (a : M ⟶ N) (b : M ⟶ L),
      IsCoherent B S hS X.1 X.2 M ∧
      supportedModules B S hS X (Set.range (ptsMap j))ᶜ (kernel a) ∧
      supportedModules B S hS X (Set.range (ptsMap j))ᶜ (cokernel a) ∧
      supportedModules B S hS X (Set.range (ptsMap j))ᶜ (kernel b) ∧
      supportedModules B S hS X (Set.range (ptsMap j))ᶜ (cokernel b) := by
  let P := etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)
  have : P.Additive := etaleModulePullback_additive B S hS j _
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX.2.2⟩
  have : Fact (HasEtaleLocalProperty B S hS U.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨(isNoetherianSpace_of_isOpenImmersion hX j hj).2.2⟩
  -- the graph of `e` in the restriction of `N ⊞ L`
  let g : P.obj N ⟶ P.obj (N ⊞ L) := P.map biprod.inl + e.hom ≫ P.map biprod.inr
  have hg₁ : g ≫ P.map biprod.fst = 𝟙 _ := by
    simp [g, Preadditive.add_comp, ← Functor.map_comp]
  have hg₂ : g ≫ P.map biprod.snd = e.hom := by
    simp only [g, Preadditive.add_comp, Category.assoc, ← Functor.map_comp, biprod.inl_snd,
      biprod.inr_snd, Functor.map_zero, zero_add]
    exact Category.comp_id e.hom
  have : Mono g := mono_of_mono_fac hg₁
  obtain ⟨M, m, -, i, hM, hm⟩ := exists_isCoherent_subobject_etaleModulePullback_iso hX j hj
    (N ⊞ L) ((isCoherent.{u, u} B S hS X.1 X.2).prop_biprod hN hL).toIsQuasicoherentOnSite
    (isCoherent_of_iso B S hS U.2
      ((modulePullbackIsoEtaleModulePullback B S hS j _).app N)
      (isCoherent_modulePullback B S hS j N hN)) g
  have ha : P.map (m ≫ biprod.fst) = i.hom := by
    rw [P.map_comp, hm, Category.assoc, hg₁, Category.comp_id]
  have hb : P.map (m ≫ biprod.snd) = i.hom ≫ e.hom := by
    rw [P.map_comp, hm, Category.assoc, hg₂]
  have h₁ := supportedModules_kernel_and_cokernel_of_isIso j (isEtale_of_isOpenImmersion B S hS hj)
    (m ≫ biprod.fst) (ha ▸ inferInstance)
  have h₂ := supportedModules_kernel_and_cokernel_of_isIso j (isEtale_of_isOpenImmersion B S hS hj)
    (m ≫ biprod.snd) (hb ▸ inferInstance)
  exact ⟨M, _, _, hM, h₁.1, h₁.2, h₂.1, h₂.2⟩

end DCAG.AlgebraicSpace
