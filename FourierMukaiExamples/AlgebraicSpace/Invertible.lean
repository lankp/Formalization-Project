/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Invertible

/-!
# Invertible objects: the space of an affine Noetherian scheme

The hypotheses of [GL26, Lemma 3.1], which tests invertibility on an étale presentation, hold for
the space of an affine locally Noetherian scheme.
-/

universe u

namespace FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace
open FourierMukai.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] Mates.monoidalD Mates.pullMonoidal

/-- **Non-vacuity of Lemma 3.1** (`lem:invertible_via_etale_presentation`): the space of an affine
locally Noetherian scheme `S` is quasi-compact and quasi-separated; the structure sheaf is an
invertible object on every algebraic space (`isInvertible_structureObj`). -/
theorem isInvertible_iff_exists_isInvertible_pull_nonVacuity (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 :=
  have hN := isNoetherianSpace_baseSpace B S hS hZ
  ⟨hN.1, hN.2.1⟩

end FourierMukai.Examples
