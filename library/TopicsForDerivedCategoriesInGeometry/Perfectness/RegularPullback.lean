/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import Preliminaries.Tags.Attribute
import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineThickSubcategory
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Descent
import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular

/-!
# Derived pullback along a morphism to a regular algebraic space

A bounded coherent complex on a regular Noetherian algebraic space is perfect, and so is its derived
pullback.  Hence the derived pullback along a morphism to a regular Noetherian algebraic space
preserves bounded coherent complexes, with the support in a given closed subset.

## Main results

* `DCAG.AlgebraicSpace.dbCohSupported_pull_of_isRegularSpace`: the derived pullback of
  bounded coherent complexes with support in a set of points.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 8.13.

## Tags

regular algebraic space, derived pullback, bounded coherent complex, support
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicSpace

open DCAG.Perfectness

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V W : AlgebraicSpaces B S hS}

/-- **Lemma 8.13** (`lem:spaces-pullback-regular`): for a morphism `a : V ⟶ W` of Noetherian
algebraic spaces with `W` regular and a set `T` of points of `W`, the derived pullback `La^*` maps
`D^b_{coh,T}(W)` into `D^b_{coh,|a|⁻¹(T)}(V)`.

Source statement: "Let $a\colon V \to W$ be a proper morphism of Noetherian algebraic spaces with
$W$ regular. Suppose that $T \subseteq |W|$ is a closed subset. Then $\mathbf{L}a^\ast$ maps
$D^b_{\operatorname{coh},T}(W)$ into $D^b_{\operatorname{coh},|a|^{-1}(T)}(V)$."

It is not needed that `a` is proper and that `T` is closed. -/
@[paper Lan26m "lem:spaces-pullback-regular"]
theorem dbCohSupported_pull_of_isRegularSpace (a : V ⟶ W) (hW : IsNoetherianSpace W)
    (hV : IsNoetherianSpace V) (hreg : IsRegularSpace W) {T : Set (Pts W)} {E : D B S hS W}
    (hE : DbCohSupported W T E) : DbCohSupported V (ptsMap a ⁻¹' T) ((pull a).obj E) :=
  ⟨perf_le_dbCoh hV.1 _ (perf_pull a (dbCoh_le_perf_of_isRegularSpace hW.1 hreg _ hE.1)),
    DirectImageLocalization.supp_pull_subset a hE.2⟩

end DCAG.AlgebraicSpace
