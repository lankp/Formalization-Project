/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.Coaisle
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Relatively perfect complexes and proper morphisms: the zero object

Every hypothesis-carrying notion of `TopicsForDerivedCategoriesInGeometry/BaseChange/Properness/`
is satisfiable.

* **Lemma 5.7, Proposition 6.2** (`isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`): over an
  affine, locally Noetherian base scheme `S`, the base space is a Noetherian algebraic space, its
  identity is proper, and the zero object is pseudo-coherent, in `D^-_coh`, `f`-perfect (and
  `f`-quasi-perfect), so every hypothesis of
  `isQuasiPerfect_of_isRelativelyPerfect`,
  `dbCoh_push_tensorObj_and_tensorPointBounded` and
  `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect` holds at once.
* **Lemma 6.1** (`exists_isGE_iff_hom_shift_eq_zero_nonVacuity`): for every quasi-compact
  quasi-separated `X` and closed `Z` with quasi-compact complement a compact generator of
  `D_{qc,Z}(X)` exists ([Stacks, Tag 0AEC]); such `(X, Z)` exist (`X` represented by an affine
  object of the site, `Z = |X|`, `exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine`).

## Main results

* `DCAG.Examples.isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`: a proper morphism of Noetherian
  spaces with a pseudo-coherent, relatively perfect object.
* `DCAG.Examples.exists_isGE_iff_hom_shift_eq_zero_nonVacuity`: a compact generator of
  `D_{qc,Z}(X)`.
* `DCAG.Examples.exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine`: the same for the space of an
  affine scheme and `Z = |X|`.

## References

* [GL26] Lemma 5.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0AEC.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped ZeroObject

namespace DCAG.Examples

open DCAG.BaseChange

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Lemma 5.7 and Proposition 6.2, non-vacuity**: over an affine, locally Noetherian base scheme
`S`, with `X = Y` the base space and `f = 𝟙`, the zero object satisfies every hypothesis of
`isQuasiPerfect_of_isRelativelyPerfect` and
`isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect`: `X`, `Y` Noetherian,
`f` proper, `E` pseudo-coherent, in `D^-_coh(Y)`, and `f`-perfect. -/
theorem isQuasiPerfect_of_isRelativelyPerfect_nonVacuity (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS
    : B.Contains S)
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      AlgebraicSpace.IsPseudoCoherent (AlgebraicSpace.baseSpace B S hS) 0 ∧ DminusCoh
        (AlgebraicSpace.baseSpace B S hS) 0 ∧
      RelativelyPerfect.IsRelativelyPerfect (𝟙 (AlgebraicSpace.baseSpace B S hS)) 0 ∧ IsQuasiPerfect
        (𝟙 (AlgebraicSpace.baseSpace B S hS)) 0 :=
  ⟨isNoetherianSpace_baseSpace B S hS,
    isProperHom_id _,
    isPseudoCoherent_of_isZero (isZero_zero _), dminusCoh_of_isZero (isZero_zero _),
    isRelativelyPerfect_of_isZero _ (isZero_zero _), isQuasiPerfect_of_isZero _ (isZero_zero _)⟩

/-- The witness of `isQuasiPerfect_of_isRelativelyPerfect_nonVacuity` over the spectrum of a field
`k` (lying in the site). -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B _ hk) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B _ hk)) :=
  let h := isQuasiPerfect_of_isRelativelyPerfect_nonVacuity B _ hk
  ⟨h.1, h.2.1⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 6.1, non-vacuity**: for every quasi-compact quasi-separated `X` and closed `T ⊆ |X|`
with quasi-compact complement, a compact generator `G` of `D_{qc,T}(X)` exists (Stacks 0AEC,
`exists_perfect_compact_generator`), and the zero object of `D_{qc,T}(X)` satisfies both sides of
`exists_isGE_iff_hom_shift_eq_zero`. -/
theorem exists_isGE_iff_hom_shift_eq_zero_nonVacuity
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    ∃ G : DqcZ X T, IsCompactObject.{u} G ∧ IsZeroDetecting G ∧
      (∃ a : ℤ, (WeakApproximability.standardTStructure X T).IsGE (0 : DqcZ X T) a) ∧
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ (0 : DqcZ X T), f = 0 := by
  obtain ⟨G, -, hGc, hGg⟩ := exists_perfect_compact_generator X hXqc hXqs T hT hTc
  exact ⟨G, hGc, hGg, ⟨0, (WeakApproximability.standardTStructure X T).isGE_of_isZero
    (isZero_zero _) 0⟩,
    ⟨0, le_rfl, fun _ _ f ↦ (isZero_zero _).eq_of_tgt f 0⟩⟩

/-- **Lemma 6.1, non-vacuity, an instance**: at `X = h_{T₀}` with `T₀` affine and `T = |X|`, `X` is
quasi-compact and quasi-separated and `|X| ∖ T = ∅` is quasi-compact (`nonVacuity_affine_univ`), so
`exists_isGE_iff_hom_shift_eq_zero_nonVacuity` applies. -/
theorem exists_isGE_iff_hom_shift_eq_zero_nonVacuity_affine
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (X : AlgebraicSpaces B S hS) (hX : X = Space.representedSpace T₀) :
    ∃ G : DqcZ X Set.univ, IsCompactObject.{u} G ∧ IsZeroDetecting G := by
  obtain ⟨hqc, hqs', hcl, hco⟩ := nonVacuity_affine_univ T₀ hT₀
  rw [← hX] at hqc hqs' hcl hco
  obtain ⟨G, hGc, hGg, -⟩ :=
    exists_isGE_iff_hom_shift_eq_zero_nonVacuity X hqc hqs' Set.univ hcl hco
  exact ⟨G, hGc, hGg⟩

end DCAG.Examples
