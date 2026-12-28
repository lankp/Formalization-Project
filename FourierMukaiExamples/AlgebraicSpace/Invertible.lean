/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Invertible
import FourierMukai.AlgebraicSpace.NoetherianPermanence
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms

/-!
# Invertible objects: the space of an affine Noetherian scheme

The hypotheses of [GL26b, Lemma 3.1], which tests invertibility on an étale presentation, hold for
the space of an affine locally Noetherian scheme.

## Main results

* `FourierMukai.Examples.isInvertible_iff_exists_isInvertible_pull_nonVacuity`: non-vacuity of
  [GL26b, Lemma 3.1] (`lem:invertible_via_etale_presentation`): the space of an affine locally
  Noetherian scheme `S` is quasi-compact and quasi-separated; the structure sheaf is an invertible
  object on every algebraic space (`isInvertible_structureObj`).

## References

* [GL26b] Lemma 3.1.
-/

universe u

namespace FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] Mates.monoidalD Mates.pullMonoidal

/-- **Non-vacuity of [GL26b, Lemma 3.1]** (`lem:invertible_via_etale_presentation`): the space of an
affine locally Noetherian scheme `S` is quasi-compact and quasi-separated; the structure sheaf is an
invertible object on every algebraic space (`isInvertible_structureObj`). -/
theorem isInvertible_iff_exists_isInvertible_pull_nonVacuity (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsQuasiSeparatedSpace (baseSpace B S hS) :=
  have hN := isNoetherianSpace_baseSpace B S hS
  ⟨hN.1, hN.2.1⟩

end FourierMukai.Examples
