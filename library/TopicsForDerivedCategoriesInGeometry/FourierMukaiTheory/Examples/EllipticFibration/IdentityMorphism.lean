/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.BaseSpace.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.RelativelyPerfect.IdentityMorphism
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Non-vacuity for
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/EllipticFibration/` (GL26
§11)

Proper flat morphisms of Noetherian spaces, the hypotheses of the results on the ideal sheaf of the
diagonal (Lemma 11.1 and Proposition 11.4), and elliptic fibrations, the hypothesis of
`isEquivalenceOn_transformOver_diagIdeal` (Theorem 1.7), exist.

* **Proposition 11.4 and Lemma 11.1** (`nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity`): over
  an affine, locally
  Noetherian base scheme `S` (e.g. `Spec k`), the base `S` as an algebraic space is Noetherian, and
  its identity is proper, flat and affine (`setup_hypotheses_satisfiable`,
  `id_properties`).
* **Elliptic fibrations** (`isEllipticFibration_id_of_isEmpty`): over an *empty* affine base
  scheme, the identity of the base space is an elliptic fibration.  Its space of points is empty
  (`isEmpty_points_of_isEmpty`: a point is represented by a morphism `Spec k ⟶ S`), so the
  Gorenstein and fibre conditions hold vacuously; Noetherianity and properness are those of the
  identity above.  The example takes `S = Spec 0`.

## Main results

* `DCAG.Examples.isEmpty_points_of_isEmpty`: over an empty base scheme, every algebraic
  space has no points: a point of `|F|` is represented by a field `k` with a morphism `Spec k ⟶
  S`, and `Spec k` is nonempty.
* `DCAG.Examples.isEllipticFibration_id_of_isEmpty`: elliptic fibrations exist
  (non-vacuity of `IsEllipticFibration`): over an empty affine base scheme `S`, the identity of
  the base space is an elliptic fibration (its base has no points, so the Gorenstein and fibre
  conditions hold vacuously).
* `DCAG.Examples.nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity`: the hypotheses of
  Proposition 11.4 and of Lemma 11.1 are satisfiable.

## Implementation notes

### Nonempty base

An elliptic fibration with *nonempty* base is in
`FourierMukaiTheory/Examples/EllipticFibration/PlaneCubic.lean`: `y² = x³ − x` over `Spec ℚ`
(`isEllipticFibration_nonVacuity`).

## References

* [GL26] Proposition 11.4, Lemma 11.1, Theorem 1.7.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Over an empty base scheme, every algebraic space has no points**: a point of `|F|` is
represented by a field `k` with a morphism `Spec k ⟶ S`, and `Spec k` is nonempty. -/
theorem isEmpty_points_of_isEmpty [IsEmpty S] (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsEmpty (points B S hS F) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨x, -⟩ := Quot.exists_rep p
  have : Nonempty (Spec (.of x.carrier)) := inferInstanceAs (Nonempty (PrimeSpectrum x.carrier))
  exact IsEmpty.false (x.toBase.base (Classical.arbitrary (Spec (.of x.carrier))))

/-- **Elliptic fibrations exist** (non-vacuity of `IsEllipticFibration`): over an empty affine
base scheme `S`, the identity of the base space is an elliptic fibration (its base has no points,
so the Gorenstein and fibre conditions hold vacuously). -/
theorem isEllipticFibration_id_of_isEmpty [IsAffine S]
    [IsLocallyNoetherian S] [IsEmpty S] :
    IsEllipticFibration (𝟙 (AlgebraicSpace.baseSpace B S hS)) := by
  have := isEmpty_points_of_isEmpty B S hS (AlgebraicSpace.baseSpace B S hS).1
  have hN := isNoetherianSpace_baseSpace B S hS
  exact ⟨hN, hN, isProperHom_id _, fun x ↦ isEmptyElim x, fun p ↦ isEmptyElim p⟩

/-- The witness: `S = Spec 0`, the empty scheme. -/
example (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of PUnit.{u + 1})))
    :
    IsEllipticFibration (𝟙 (AlgebraicSpace.baseSpace B _ hk)) :=
  have : IsEmpty (Spec (.of PUnit.{u + 1})) :=
    ⟨fun p ↦ p.isPrime.ne_top (Subsingleton.elim _ _)⟩
  isEllipticFibration_id_of_isEmpty B _ hk

/-- **The hypotheses of Proposition 11.4 and of Lemma 11.1 are satisfiable**: over an affine,
locally Noetherian base scheme `S`, take `X = Y = T` the base space and `f = t = 𝟙`: Noetherian,
proper, flat and affine. -/
theorem nonempty_baseChangeKernel_diagIdeal_iso_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      IsFlatHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      IsAffineHom B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom :=
  ⟨isNoetherianSpace_baseSpace B S hS,
    isProperHom_id _,
    AlgebraicSpace.isFlatHom_id _, (id_properties _).2.2.2.2.2.2⟩

end DCAG.Examples
