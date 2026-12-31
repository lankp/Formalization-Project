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
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity

/-!
# Nagata compactifications: the identity morphism

The identity of the space of an affine, locally Noetherian scheme is proper and has a Nagata
compactification, the hypotheses under which `f^× ≅ f^!` ([GL26, Lemma 2.22]); in particular over a
field.

## Main results

* `DCAG.Examples.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`: the
  hypotheses of `nonempty_upperTimes_iso_upperShriek_of_isProperHom` are jointly satisfiable.

## References

* [GL26] Lemma 2.22.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.Duality
open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **The hypotheses of Lemma 2.22 are jointly satisfiable**: over an affine, locally Noetherian
base scheme `S`, the identity of the base space is a proper 1-morphism of
`(Sp/S)_{Noeth,sep,fp}` with a Nagata compactification. -/
theorem nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      Nonempty (Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))) :=
  ⟨isNoethSepFpHom_id (isNoetherianSpace_baseSpace B S hS),
    isProperHom_id _,
    ⟨Compactification.ofIsProper _ (isProperHom_id _)⟩⟩

/-- Example: over `Spec k`, `k` a field. -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    :
    IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B _ hk)) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B _ hk)) ∧
      Nonempty (Compactification (𝟙 (AlgebraicSpace.baseSpace B _ hk))) :=
  nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B _ hk

end DCAG.Examples
