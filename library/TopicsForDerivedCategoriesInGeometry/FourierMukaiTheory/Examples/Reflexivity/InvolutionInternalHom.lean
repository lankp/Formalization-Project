/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.BaseSpace.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import TopicsForDerivedCategoriesInGeometry.Duality.Basic
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.Compactification
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Involution

/-!
# Reflexivity with respect to the upper shriek of the structure sheaf: the identity

For a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces every `f`-perfect pseudo-coherent
complex is derived `f^!𝒪_X`-reflexive (`isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`,
[GL26, Lemma 8.5]).  The hypotheses hold for the identity of the space of an affine Noetherian
scheme and the zero object, and so does the conclusion.

## Main results

* `DCAG.Examples.nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek`: hypotheses and
  conclusion for the identity and the zero object.

## References

* [GL26] Lemma 8.5.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.Reflexivity
open DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect
  DCAG.RelativelyQuasiPerfect

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open ZeroObject in
/-- **Non-vacuity of Lemma 8.5**: over an affine Noetherian base `S`, `f = 𝟙_{h_S}`
is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata compactification `c`, `E = 0` is
`f`-perfect and pseudo-coherent, and the conclusion of
`Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek` holds. -/
theorem nonVacuity_isIso_reflexMap_and_isDerivedReflexive_upperShriek
    [IsAffine S] [IsNoetherian S] :
    ∃ (hf : IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (_ : IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (c : Duality.Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))),
      RelativelyPerfect.IsRelativelyPerfect (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) ∧
      AlgebraicSpace.IsPseudoCoherent (AlgebraicSpace.baseSpace B S hS)
        (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) ∧
      IsIso (reflexMap (0 : D B S hS (AlgebraicSpace.baseSpace B S hS))
        ((upperShriek
          c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
            (IntegralTransform.structureQcObj (AlgebraicSpace.baseSpace B S hS))).obj) := by
  obtain ⟨hf, hfp, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
  have hrp := isRelativelyPerfect_of_isZero (𝟙 (AlgebraicSpace.baseSpace B S hS))
    (isZero_zero (D B S hS (AlgebraicSpace.baseSpace B S hS)))
  have hpc := isPseudoCoherent_of_isZero (isZero_zero (D B S hS (AlgebraicSpace.baseSpace B S hS)))
  exact ⟨hf, hfp, c, hrp, hpc,
    (DCAG.Reflexivity.isIso_reflexMap_and_isDerivedReflexive_upperShriek hf hfp c hrp
      hpc).1⟩

end DCAG.Examples
