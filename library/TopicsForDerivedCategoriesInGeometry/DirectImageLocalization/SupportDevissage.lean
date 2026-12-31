/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
import TriangulatedCategories.TStructure.CohomologyDevissage

/-!
# Dévissage for complexes supported in a closed subspace

Let `i : Z ⟶ V` be a closed immersion of Noetherian algebraic spaces.  A triangulated subcategory of
`D(V)` which contains the modules `i_*G`, for `G` a coherent module on `Z`, contains every bounded
coherent complex supported in the image of `i`.  Closure under direct summands is not needed.

## Main results

* `DCAG.AlgebraicSpace.dbCohSupported_range_le_of_forall_push_single`: the dévissage.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the first
  paragraph of the proof of Proposition 5.4.

## Tags

dévissage, coherent module, closed immersion, support
-/

public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Z V : AlgebraicSpaces B S hS}

/-- Let `i : Z ⟶ V` be a closed immersion into a Noetherian algebraic space.  A triangulated
subcategory of `D(V)` which contains the coherent modules killed by the ideal of `Z` contains the
coherent modules supported in the image of `i`: such a module is killed by a power of the ideal
([Stacks, Tag 07UK]). -/
private theorem prop_single_of_isCoherent_of_forall_annihilated (hV : IsNoetherianSpace V)
    (i : Z ⟶ V) (hi : IsClosedImmersion B S hS i.hom) (P : ObjectProperty (D B S hS V))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ M : Space.Modules.{u, u} B S hS V.1 V.2, IsCoherent B S hS V.1 V.2 M →
      AnnihilatedByKerIdeal B S hS i M → P ((DerivedCategory.singleFunctor _ 0).obj M))
    {M : Space.Modules.{u, u} B S hS V.1 V.2} (hM : IsCoherent B S hS V.1 V.2 M)
    (hs : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj M) ⊆
      Set.range (ptsMap i)) : P ((DerivedCategory.singleFunctor _ 0).obj M) := by
  let I : IdealSheaves B S hS V.1 V.2 := SheafOfModules.kerIdeal (structureSharp B S hS i)
  obtain ⟨n, hn⟩ := (exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus B S hS
    V hV M hM I (isQuasicoherentOnSite_kerIdeal_structureSharp B S hS i hi)).2
      (hs.trans (range_pointsMap_subset_idealZeroLocus_kerIdeal B S hS i hi))
  let e : idealPowModule I 0 M ≅ M :=
    ⟨(idealPowSubmodule I 0 M).ι, idealPowZeroSection I M, ι_idealPowZeroSection I M,
      idealPowZeroSection_ι I M⟩
  exact P.prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso e)
    (prop_single_of_idealPowSubmodule_eq_bot i P hi hV.2.2 h hM hn (Nat.zero_le n))

/-- **The dévissage.**  Let `i : Z ⟶ V` be a closed immersion into a Noetherian algebraic space.  A
triangulated subcategory `P` of `D(V)` which contains `Ri_*G` for every coherent module `G` on `Z`
contains `D^b_{coh,|i|(|Z|)}(V)`. -/
theorem dbCohSupported_range_le_of_forall_push_single (hV : IsNoetherianSpace V) (i : Z ⟶ V)
    (hi : IsClosedImmersion B S hS i.hom) (P : ObjectProperty (D B S hS V)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ G : Space.Modules.{u, u} B S hS Z.1 Z.2, IsCoherent B S hS Z.1 Z.2 G →
      P ((push i).obj ((DerivedCategory.singleFunctor _ 0).obj G))) :
    DbCohSupported V (Set.range (ptsMap i)) ≤ P := by
  have hZ : IsNoetherianSpace Z := BaseChange.isNoetherianSpace_of_isProperHom i hV
    (isProper_of_isClosedImmersion B S hS Z.2 V.2 i.hom hi)
  have h₁ (M : Space.Modules.{u, u} B S hS V.1 V.2) (hM : IsCoherent B S hS V.1 V.2 M)
      (hann : AnnihilatedByKerIdeal B S hS i M) :
      P ((DerivedCategory.singleFunctor _ 0).obj M) := by
    obtain ⟨G, hG, ⟨e⟩⟩ :=
      exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal B S hS hZ.2.2 i hi M hM hann
    exact P.prop_of_iso (derivedModulePushforwardSingleIsoOfIsAffineHom B S hS i
      (isAffineHom_of_isClosedImmersion B S hS i.hom hi) G hG.toIsQuasicoherentOnSite ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso e) (h G hG)
  rintro E ⟨hE, hs⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hE.1.1
  refine DerivedCategory.TStructure.t.prop_of_bounded_of_forall_cohomology P
    ⟨⟨a, (DerivedCategory.isGE_iff E a).2 ha⟩, b, (DerivedCategory.isLE_iff E b).2 hb⟩ fun n ↦
      P.prop_of_iso ((DerivedCategory.cohomologyIsoSingleHomology _ n).app E).symm ?_
  exact prop_single_of_isCoherent_of_forall_annihilated hV i hi P h₁
    (((BaseChange.dbCoh_iff_of_isNoetherian hV E).1 hE).2 n)
    ((cohomologySupportedOn_iff_supp_subset V _ E).2 hs n)

end DCAG.AlgebraicSpace
