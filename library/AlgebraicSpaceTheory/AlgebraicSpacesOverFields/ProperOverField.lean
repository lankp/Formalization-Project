/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Charts
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence

/-!
# Proper algebraic spaces over a field

A proper algebraic space over a field satisfies the finiteness conditions used in the study of its
derived category.

## Main results

* `DCAG.AlgebraicSpace.isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType`: a
  proper algebraic space over a field is decent, quasi-compact and locally of finite type.
* `DCAG.AlgebraicSpace.isNoetherianSpace_fieldSpace`,
  `DCAG.AlgebraicSpace.isNoetherianSpace_of_isProperHom_fieldSpace`: the spectrum of a
  field, and a proper algebraic space over it, are Noetherian.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 6.5, proof.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- A proper algebraic space over a field is decent, quasi-compact and locally of finite type. -/
theorem isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType
    {Y : AlgebraicSpaces B S hS} {f : Y ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) :
    IsDecentSpace B S hS Y.1 ∧ IsQuasiCompactSpace B S hS Y.1 ∧
      IsLocallyOfFiniteType B S hS f.hom := by
  have hA : IsAffine ((BigFppfOver.toScheme B S hS).obj (fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  exact ⟨isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS Y.1 Y.2
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS Y.2
        (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS _ hA)
        (isQuasiCompact_of_isClosedImmersion' B S hS hf.1)),
    isQuasiCompactSpace_of_isQuasiCompact B S hS (fieldSpace hS hk σ).2
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hA) f.hom hf.2.1.2, hf.2.1.1⟩

/-- The spectrum of a field is a Noetherian algebraic space. -/
theorem isNoetherianSpace_fieldSpace :
    IsNoetherianSpace (fieldSpace hS hk σ) :=
  have hA : IsAffine ((BigFppfOver.toScheme B S hS).obj (fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hA,
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS _ hA,
    hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) _ (Iso.refl _)
      (inferInstanceAs (IsLocallyNoetherian (Spec (.of k))))⟩

/-- A proper algebraic space over a field is Noetherian. -/
theorem isNoetherianSpace_of_isProperHom_fieldSpace
    {Y : AlgebraicSpaces B S hS} {f : Y ⟶ fieldSpace hS hk σ} (hf : IsProperHom f) :
    IsNoetherianSpace Y :=
  DCAG.BaseChange.isNoetherianSpace_of_isProperHom f isNoetherianSpace_fieldSpace hf

end DCAG.AlgebraicSpace
