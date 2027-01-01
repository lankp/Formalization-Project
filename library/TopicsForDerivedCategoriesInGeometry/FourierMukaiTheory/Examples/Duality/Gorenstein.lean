/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Morphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.BaseSpace.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Invertible
import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural
import TopicsForDerivedCategoriesInGeometry.Duality.Gorenstein

/-!
# Gorenstein morphisms: the identity

The identity of the space of an affine, locally Noetherian scheme is a proper flat morphism of
Noetherian spaces, and it is Gorenstein, by the criterion that `f^!𝒪` is invertible ([GL26b,
Lemma 4.3]).

## Main results

* `DCAG.Examples.isGorenstein_iff_isInvertible_upperShriek_structureQcObj_nonVacuity`:
  over an affine
  locally Noetherian base `S`, the identity of the space of `S` is a proper flat morphism of
  Noetherian algebraic spaces with a Nagata compactification; `𝟙^!𝒪_S ≅ 𝒪_S` is invertible, and so
  the identity is Gorenstein.

## References

* [GL26b] Lemma 4.3.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  _root_.AlgebraicGeometry
open AlgebraicGeometry.Space
open DCAG.Duality
open DCAG.AlgebraicSpace
open DCAG.IntegralTransform
open DCAG.Duality (ftsHomToBase)

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Non-vacuity of [GL26b, Lemma 4.3]** (`lem:Gorenstein_morphism_iff_invertible`): over an affine
locally Noetherian base `S`, the identity of the space of `S` is a proper flat morphism of
Noetherian algebraic spaces with a Nagata compactification; `𝟙^!𝒪_S ≅ 𝒪_S` is invertible, and so the
identity is Gorenstein. -/
theorem isGorenstein_iff_isInvertible_upperShriek_structureQcObj_nonVacuity (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))),
      IsProper B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom ∧
        IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
          _).hom ∧
        @IsInvertible _ _ (Mates.monoidalD (AlgebraicSpace.baseSpace B S hS))
          ((upperShriek c hN.1 hN.2.1).obj (structureQcObj (AlgebraicSpace.baseSpace B S hS))).obj ∧
        Space.IsGorenstein B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B
          S hS ⟶ _).hom := by
  have hN := AlgebraicSpace.isNoetherianSpace_baseSpace B S hS
  let c := Compactification.ofProper (𝟙 (AlgebraicSpace.baseSpace B S hS))
    (AlgebraicSpace.isProperHom_id _)
  have hfl : IsFlat B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    _).hom :=
    isFlat_id B S hS (AlgebraicSpace.baseSpace B S hS).2
  obtain ⟨e⟩ := nonempty_upperShriek_iso_id rfl c hN
  let _ := Mates.monoidalD (AlgebraicSpace.baseSpace B S hS)
  have hinv := isInvertible_of_iso ((ObjectProperty.ι _).mapIso (e.app (structureQcObj _))).symm
    (isInvertible_structureObj (AlgebraicSpace.baseSpace B S hS))
  exact ⟨hN, c, AlgebraicSpace.isProperHom_id _, hfl, hinv,
    (isGorenstein_iff_isInvertible_upperShriek_structureQcObj hN (AlgebraicSpace.isProperHom_id _)
      hfl
      c).2 hinv⟩

end DCAG.Examples
