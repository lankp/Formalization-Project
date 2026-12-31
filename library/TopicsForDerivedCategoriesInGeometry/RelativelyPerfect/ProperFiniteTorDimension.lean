/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.CoherentTestObjects
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.EtaleLocality
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimension

/-!
# Proper morphisms of finite tor-dimension are quasi-perfect

The derived direct image along a proper morphism of finite tor-dimension between Noetherian
algebraic spaces preserves perfect complexes.

## Main results

* `DCAG.RelativelyPerfect.isQuasiPerfectHom_of_isProperHom`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 5.5.
* [GL26, Theorem 1.3, Remarks 4.2 and 5.2].

## Tags

quasi-perfect morphism, finite tor-dimension, proper morphism, algebraic space
-/

public section

open CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.5** (`lem:quasi-perfect_morphism`): a proper morphism `f : Y ⟶ X` of finite
tor-dimension to a Noetherian algebraic space is quasi-perfect: `Rf_*` sends perfect complexes to
perfect complexes.  The space `Y` is then Noetherian.

Source statement: "A proper morphism $f\colon Y \to X$ of finite tor-dimension between Noetherian
algebraic spaces is quasi-perfect." -/
@[paper Lan26g "lem:quasi-perfect_morphism"]
theorem isQuasiPerfectHom_of_isProperHom
    {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : HasGlobalFiniteTorDimension f) : IsQuasiPerfectHom f :=
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hO := (isRelativelyPerfect_structureDerived_iff f).2 h
  have hpc : AlgebraicSpace.IsPseudoCoherent Y (structureDerived Y) :=
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (isPerfect_unit Y)
  have hO' := (BaseChange.isRelativelyPerfect_tfae f hX hY hf _ hO.dqc hpc).out 1 3
  (DCAG.RelativelyPerfect.isQuasiPerfectHom_iff_isQuasiPerfect_structureDerived f).2
    (hO'.1 hO)

end DCAG.RelativelyPerfect
