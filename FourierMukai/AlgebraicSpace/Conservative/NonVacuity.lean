/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Conservative.Flat
import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
import FourierMukai.WeakApproximability.AlgebraicSpace.Approximable
import FourierMukai.AlgebraicSpace.NonVacuity
import FourierMukai.Statements.NonVacuity

/-!
# Identities and isomorphisms of algebraic spaces: surjective and quasi-affine

## Main results

* `isSurjective_id`: the identity of an algebraic space is surjective on points.
* `isQuasiAffineHom_of_isIso`: an isomorphism of algebraic spaces is quasi-affine, by base change of
  the identity (Stacks 03WO).

The hypotheses of the results of `FourierMukai/AlgebraicSpace/Conservative/` are satisfied by the
statements of `FourierMukaiExamples/AlgebraicSpace/Conservative.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The identity of an algebraic space is surjective. -/
theorem isSurjective_id (X : AlgebraicSpaces B S hS) :
    IsSurjective B S hS (𝟙 X : X ⟶ X).hom := by
  change Function.Surjective (pointsMap B S hS X.1 (𝟙 X.1))
  rw [pointsMap_id]
  exact Function.surjective_id

/-- An isomorphism of algebraic spaces is quasi-affine: it is the base change of `𝟙` along an
isomorphism (Stacks 03WO, AxiomMath's `IsQuasiAffineHom.of_isPullback`). -/
theorem isQuasiAffineHom_of_isIso {X Y : AlgebraicSpaces B S hS} (e : X ⟶ Y) [IsIso e] :
    IsQuasiAffineHom e := by
  have : IsIso e.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e))
  have sq : IsPullback e.hom e.hom (𝟙 Y.1) (𝟙 Y.1) := IsPullback.of_horiz_isIso ⟨rfl⟩
  exact AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback sq (isQuasiAffineHom_id Y)

end FourierMukai.AlgebraicSpace
