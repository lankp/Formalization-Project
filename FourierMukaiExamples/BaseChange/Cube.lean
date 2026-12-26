/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.CubeIsomorphisms

/-!
# The cube of a flat base change: the identity cube

The cube of identities of an algebraic space, with the zero kernel, satisfies the hypotheses under
which the base change morphism of the cube is an isomorphism.
-/

universe u

namespace FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  FourierMukai.BaseChange.FMCube
open FourierMukai.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of `isIso_beta_app_of_isFlat`**: the identity cube on any algebraic
space, with a
zero kernel, satisfies all its hypotheses (identities are flat, quasi-compact and
quasi-separated: AxiomMath's `isFlat_id`, `isQuasiCompact_of_isIso`, `isQuasiSeparated_of_mono`). -/
theorem isIso_beta_app_of_isFlat_nonVacuity (X : AlgebraicSpaces B S hS) :
    IsFlat B S hS (constFMCube (AlgebraicSpaces B S hS) X).f'₂.hom ∧
      IsQuasiCompact B S hS (constFMCube (AlgebraicSpaces B S hS) X).t₁.hom ∧
      IsQuasiSeparated B S hS (constFMCube (AlgebraicSpaces B S hS) X).t₁.hom ∧
      IsQuasiCompact B S hS (constFMCube (AlgebraicSpaces B S hS) X).t'.hom ∧
      IsQuasiSeparated B S hS (constFMCube (AlgebraicSpaces B S hS) X).t'.hom ∧
      AlgebraicSpace.Dqc X (zeroObj X) :=
  ⟨isFlat_id B S hS X.2, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, AlgebraicSpace.Dqc_of_isZero
      (isZero_zeroObj X)⟩

end FourierMukai.Examples
