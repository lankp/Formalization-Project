/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.Scheme.WeakApproximability.ModuleWeakApproximability
public import TriangulatedCategories.WeakApproximability.Gluing
public import TriangulatedCategories.WeakApproximability.GluingNonVacuity

/-!
# Weak approximability and compact generators in `D(𝒪_X)`

The derived category `D(𝒪_X)` of an algebraic space (`AlgebraicSpace.D`, at
`HasDerivedCategory.standard`) has morphisms in `Type (u + 1)` and direct sums indexed by `Type u`.
The notions of `library/TriangulatedCategories/WeakApproximability/Defs.lean` at `w = u` are the
ones that fit it. They are satisfiable at `w = u`, `v = u + 1`, and so are the hypotheses of the
gluing theorem for weakly approximable categories: if the outer terms of a recollement are weakly
approximable and `G'` is a compact generator of the middle term `D`, then `D` is weakly approximable
if and only if `Hom(G', G'[n]) = 0` for `n ≫ 0`
(`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement`, [LP26, Theorem 1.1]).

## Main results

* `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero_D`: every hypothesis of
  `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ` at `w = u` holds for the trivial
  recollement of the zero subcategory of `D(𝒪_X)`, a category with morphisms in `Type (u + 1)`.
* `isCompactAb_zero_D`: `0 : D(𝒪_X)` is compact for `Type u`-indexed sums.
* `exists_isCompactAb_and_isZeroDetecting_dqcZ`: for `X` quasi-compact quasi-separated and `T ⊆ |X|`
  closed with quasi-compact complement, `D_{qc,T}(X)` (morphisms in `Type (u + 1)`) has
  `Type u`-indexed direct sums ([Stacks, Tag 08F3]) and a single generator `P` that is compact in
  the sense of `IsCompactAb.{u}`, detects zero objects through its shifts, and classically generates
  the compact objects (`IsClassicalGeneratorOnCompacts.{u}`).  From
  `AlgebraicSpace.dqcZ_compactlyGenerated` through the bridges of
  `library/TriangulatedCategories/StacksBridges.lean`.
* `exists_isCompactAb_dqcZ_representedSpace`: at an affine `X = h_{T₀}` and `T = |X|`, `D_{qc}(X)`
  has `Type u`-indexed direct sums and an `IsCompactAb.{u}` object (the perfect generator).
* `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_zero`,
  `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero`: every hypothesis of the
  gluing theorem holds for the trivial recollement `0 → ZeroSubcategory C → ZeroSubcategory C`, for
  every triangulated `C` (any Hom universe `v`, any coproduct universe `w`).
* `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_affine`: the same for the trivial
  recollement `0 → D(A) → D(A)` of the derived category of a commutative ring `A`, with `G'` the
  regular module; an example at `A = ℤ`.

## Implementation notes

`exists_isCompactAb_and_isZeroDetecting_dqcZ` and `exists_isCompactAb_dqcZ_representedSpace` use the
theorem `AlgebraicSpace.dqcZ_compactlyGenerated` (`D_{qc,T}(X)` has direct sums and is generated by
one perfect object).

## References

* [GL26] Lemma A.9.
* [LP26] Theorem 1.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F3, 0AEC, 0AED, 0GFD.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.WeakApproximability
open scoped ZeroObject

namespace DCAG.Examples

open DCAG.CategoricalPreliminaries

universe w v u

/-! ### The trivial recollements -/

section TrivialRecollement

/-- **LP26 Theorem 1.1** (`thm:glueing_weak_approx`), non-vacuity: for every triangulated `C`, the
trivial recollement `0 → ZeroSubcategory C → ZeroSubcategory C` meets every hypothesis of
`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement`. -/
theorem isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_zero (C : Type u) [Category.{v} C]
    [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] :
    IsWeaklyApproximable.{v} (ZeroSubcategory C) ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : (⟨0, isZero_zero C⟩ : ZeroSubcategory C) ⟶
        (⟨0, isZero_zero C⟩ : ZeroSubcategory C)⟦n⟧, f = 0 :=
  isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
    (WeakApproximability.NonVacuity.trivialRecollement (ZeroSubcategory C))
    (ZeroSubcategory.isWeaklyApproximable _) (ZeroSubcategory.isWeaklyApproximable C) _
    (isCompactAb_of_isZero (ZeroSubcategory.isZero _))
    (fun {E} _ ↦ ZeroSubcategory.isZero E)

/-- The gluing theorem for weakly approximable categories ([LP26, Theorem 1.1]) for a coproduct
universe `w` (`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ`), an example: for
every triangulated `C`, with **any** Hom universe `v` and any coproduct universe `w`, the trivial
recollement `0 → ZeroSubcategory C → ZeroSubcategory C` meets every hypothesis of
`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ` at `w` (`ZeroSubcategory C` has
`w`-small morphism types, `Type w`-indexed coproducts, and is weakly approximable for `w`).  At
`C = D(𝒪_X)`, `v = u + 1`, `w = u`:
`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero_D`
(`FourierMukaiTheory/Examples/WeakApproximability/Recollement.lean`). -/
theorem isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero (C : Type u)
    [Category.{v}
    C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] :
    IsWeaklyApproximable.{w} (ZeroSubcategory C) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (⟨0, isZero_zero C⟩ : ZeroSubcategory C) ⟶
          (⟨0, isZero_zero C⟩ : ZeroSubcategory C)⟦n⟧, f = 0 :=
  isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ.{w}
    (WeakApproximability.NonVacuity.trivialRecollement (ZeroSubcategory C))
    (ZeroSubcategory.isWeaklyApproximable _)
    (ZeroSubcategory.isWeaklyApproximable C) _
    (isCompactAb_of_isZero (ZeroSubcategory.isZero _))
    (fun {E} _ ↦ ZeroSubcategory.isZero E)

/-- **LP26 Theorem 1.1** (`thm:glueing_weak_approx`), non-vacuity with a nonzero middle term: for
every commutative ring `A`, the trivial recollement `0 → D(A) → D(A)`, with `G'` the regular
module, meets every hypothesis of `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement`.  It
is stated at every model of `D(A)` with morphisms in `Type u`, the universe of its coproducts
(`library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/ModuleDerivedCategory.lean`). -/
theorem isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_affine (A : Type u) [CommRing A]
    [HasDerivedCategory.{u} (ModuleCat.{u} A)] :
    IsWeaklyApproximable.{u} (DerivedCategory (ModuleCat.{u} A)) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦n⟧, f = 0 :=
  let W := Affine.weakApproximationData A
  isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement
    (WeakApproximability.NonVacuity.trivialRecollement _)
    (ZeroSubcategory.isWeaklyApproximable _) ⟨W⟩ W.G W.G_compact W.G_isZeroDetecting

attribute [local instance] ModuleCat.hasDerivedCategory in
/-- Non-vacuity at a concrete ring:
`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_affine` over `ℤ`, on AxiomMath's locally
small model `ModuleCat.hasDerivedCategory`. -/
example : IsWeaklyApproximable.{0} (DerivedCategory (ModuleCat.{0} ℤ)) ↔
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ))⟦n⟧, f = 0 :=
  isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_affine ℤ

end TrivialRecollement

section D

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The gluing theorem for weakly approximable categories ([LP26, Theorem 1.1],
`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ`) at `w = u` on `D(𝒪_X)`, whose
morphisms are in `Type (u + 1)`, an example: the trivial recollement
`0 → ZeroSubcategory D(𝒪_X) → ZeroSubcategory D(𝒪_X)` meets every hypothesis
(`isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero`). -/
theorem isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero_D
    (X : AlgebraicSpaces B S
    hS) :
    IsWeaklyApproximable.{u}
        (ZeroSubcategory (AlgebraicSpace.D B S hS X)) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (⟨0, isZero_zero _⟩ : ZeroSubcategory (AlgebraicSpace.D B S hS X)) ⟶
          (⟨0, isZero_zero _⟩ : ZeroSubcategory (AlgebraicSpace.D B S hS X))⟦n⟧,
          f = 0 :=
  isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ_zero.{u}
    (AlgebraicSpace.D B S hS X)

/-- The zero object of AxiomMath's `D(𝒪_X)` is compact for `Type u`-indexed direct sums
(`IsCompactAb.{u}`), equivalently AxiomMath's `IsCompactObject.{u}`. -/
theorem isCompactAb_zero_D (X : AlgebraicSpaces B S hS) :
    IsCompactAb.{u} (0 : AlgebraicSpace.D B S hS X) ∧
      IsCompactObject.{u} (0 : AlgebraicSpace.D B S hS X) :=
  ⟨isCompactAb_of_isZero (isZero_zero _),
    (isCompactObject_iff_isCompactAb _).2
      (isCompactAb_of_isZero (isZero_zero _))⟩

end D

section Supported

open DCAG.AlgebraicSpace

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **GL26 Lemma A.9** (`lem:preferred_eq_class`), generation part: one perfect object generates the
complexes with support in `T`, in the notions of
`library/TriangulatedCategories/WeakApproximability/Defs.lean` at `w = u`: for `X` quasi-compact
quasi-separated and `T ⊆ |X|` closed with `|X| ∖ T` quasi-compact, `D_{qc,T}(X)` (morphisms in
`Type (u + 1)`) has `Type u`-indexed direct sums and a generator `P` that is compact for those sums
(`IsCompactAb.{u}`), detects zero objects through its shifts, and classically generates the compact
objects (`IsClassicalGeneratorOnCompacts.{u}`).  From `AlgebraicSpace.dqcZ_compactlyGenerated`
([Stacks, Tag 0AEC]) and the bridges `isCompactObject_iff_isCompactAb`,
`isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq`.  That the standard `t`-structure is in the
preferred equivalence class is `pec_of_qcqs` ([GL26, Lemma A.9]). -/
theorem exists_isCompactAb_and_isZeroDetecting_dqcZ
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    HasCoproducts.{u} (DqcZ X T) ∧
      ∃ P : DqcZ X T, IsCompactAb.{u} P ∧ IsZeroDetecting P ∧
        IsClassicalGeneratorOnCompacts.{u} P := by
  obtain ⟨hcop, ⟨P, -, hPc, hPg, htri⟩, -⟩ :=
    dqcZ_compactlyGenerated X hXqc hXqs T hT hTc
  have := hcop
  have hPc' := (isCompactObject_iff_isCompactAb P).1 hPc
  exact ⟨hcop, P, hPc', hPg,
    (isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq P hPc').2 htri⟩

/-- Non-vacuity of `exists_isCompactAb_and_isZeroDetecting_dqcZ`: at an affine `X = h_{T₀}` and
`T = |X|`, every hypothesis holds, so `D_{qc}(X)`, a category with morphisms in `Type (u + 1)`, has
`Type u`-indexed direct sums and an `IsCompactAb.{u}` object. -/
theorem exists_isCompactAb_dqcZ_representedSpace
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    HasCoproducts.{u} (DqcZ (Space.representedSpace T₀) Set.univ) ∧
      ∃ P : DqcZ (Space.representedSpace T₀) Set.univ, IsCompactAb.{u} P := by
  obtain ⟨hqc, hqs', hcl, hco⟩ := nonVacuity_affine_univ T₀ hT₀
  obtain ⟨hcop, P, hP, -⟩ := exists_isCompactAb_and_isZeroDetecting_dqcZ
    (Space.representedSpace T₀) hqc hqs' Set.univ hcl hco
  exact ⟨hcop, P, hP⟩

end Supported

end DCAG.Examples
