/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.NonVacuity

/-!
# `D(𝒪_X)` is locally `u`-small; LP26 Theorem 1.1 on algebraic spaces

AxiomMath's derived category `D(𝒪_X)` of an algebraic space (`AlgebraicSpace.D`) has morphisms in
`Type (u + 1)` and direct sums indexed by `Type u`. LP26 Theorem 1.1 (`thm:glueing_weak_approx`) in
the form that fits it,
`WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ` at `w = u`,
asks the three categories of the recollement to be locally `u`-small.

The proofs use AxiomMath's
`DerivedCategory.locallySmall_of_isGrothendieckAbelian` (Stacks 079Q).

## Main results

* `locallySmall_D`: `D(𝒪_X)` is locally `u`-small (Stacks 079Q), an instance.
* `locallySmall_dqcZ`: `D_{qc,T}(X)` is locally `u`-small, an instance.
* `locallySmall_qcohDerived`: `D_qc(X)` is locally `u`-small, an instance.
* `exists_hom_shift_eq_zero_of_recollement_dqcZ`: LP26 Theorem 1.1 (`thm:glueing_weak_approx`) for a
  recollement `D_{qc,T₁}(X₁) → D_{qc,T}(X) → D_{qc,T₂}(X₂)` with `T₁, T, T₂` closed. Compactness is
  AxiomMath's `IsCompactObject.{u}`, equivalent to `IsCompactAb.{u}`
  (`CategoricalPreliminaries.isCompactObject_iff_isCompactAb`).

## References

* [LP26] Theorem 1.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06UQ, 079Q, 08F3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.WeakApproximability

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Local smallness, in the instance context of
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean` -/

section D

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **`D(𝒪_X)` is locally `u`-small** (Stacks 079Q,
`DerivedCategory.locallySmall_of_isGrothendieckAbelian`): AxiomMath's derived
category of an algebraic space, whose morphisms are in `Type (u + 1)`, has `u`-small morphism types.
-/
instance locallySmall_D (X : AlgebraicSpaces B S hS) : LocallySmall.{u}
    (AlgebraicSpace.D B S hS X) :=
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  DerivedCategory.locallySmall_of_isGrothendieckAbelian _

end D

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] isTriangulated_qcohDerived

attribute [local instance] isTriangulated_qcohDerived_represented
  isTriangulated_support_represented

attribute [instance] DCAG.WeakApproximability.locallySmall_dqcZ

/-- **`D_qc(X)` is locally `u`-small** (Stacks 079Q,
`DerivedCategory.locallySmall_of_isGrothendieckAbelian`; a full subcategory of
`D(𝒪_X)`). -/
instance locallySmall_qcohDerived (X : AlgebraicSpaces B S hS) :
    LocallySmall.{u} (AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :=
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have : LocallySmall.{u} (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :=
    DerivedCategory.locallySmall_of_isGrothendieckAbelian _
  inferInstance

/-- **LP26 Theorem 1.1** (`thm:glueing_weak_approx`) on algebraic spaces.  Let
`D_{qc,T₁}(X₁) → D_{qc,T}(X) → D_{qc,T₂}(X₂)` be a recollement of supported derived categories of
algebraic spaces, `T₁, T, T₂` closed, with the outer terms weakly approximable, and let `G'` be a
compact generator of `D_{qc,T}(X)`.  Then `D_{qc,T}(X)` is weakly approximable if and only if
`Hom(G', G'[n]) = 0` for `n ≫ 0`.
This is `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ` for direct sums indexed by
`Type u`; the proof uses Stacks 079Q (`locallySmall_dqcZ`), Stacks 08F3 and the remark preceding
0AED (direct sums), and Stacks 06UQ and AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`. -/
theorem exists_hom_shift_eq_zero_of_recollement_dqcZ {X₁ X X₂ : AlgebraicSpaces B S hS}
    {T₁ : Set (points B S hS X₁.1)} {T : Set (points B S hS X.1)}
    {T₂ : Set (points B S hS X₂.1)} (hT₁ : IsClosed T₁) (hT : IsClosed T) (hT₂ : IsClosed T₂)
    (R : Recollement (DqcZ X₁ T₁) (DqcZ X T) (DqcZ X₂ T₂))
    (hZ : IsWeaklyApproximable.{u} (DqcZ X₁ T₁))
    (hU : IsWeaklyApproximable.{u} (DqcZ X₂ T₂))
    (G' : DqcZ X T) (hG'c : IsCompactObject.{u} G') (hG'g : IsZeroDetecting G') :
    IsWeaklyApproximable.{u} (DqcZ X T) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 := by
  have : HasCoproducts.{u} (DqcZ X₁ T₁) :=
    hasCoproducts X₁ T₁ hT₁
  have : HasCoproducts.{u} (DqcZ X T) :=
    hasCoproducts X T hT
  have : HasCoproducts.{u} (DqcZ X₂ T₂) :=
    hasCoproducts X₂ T₂ hT₂
  exact isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ.{u} R hZ hU G'
    ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G').1 hG'c) hG'g

end DCAG.WeakApproximability
