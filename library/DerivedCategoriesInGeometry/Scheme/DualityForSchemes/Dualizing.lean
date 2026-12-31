/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Descent.FlatBaseChange
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
public import SchemeTheory.MorphismsOfSchemes.Properties.Excellent
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Basic

/-!
# Dualizing complexes on the normalization in an algebra over the function field

## Main results

* `AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_fromNormalizationIn`: for the
  normalization `g : V ⟶ W` in a finite algebra over the function field, `g^!` maps dualizing
  complexes to dualizing complexes.
* `AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_of_isProper`: the same for a
  proper morphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 9.16 (1) and
  9.17.
-/

public section

open CategoryTheory DCAG.Duality

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W Y : Scheme.{u}} [IsNoetherian W]

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the dualizing complex.

Source statement: "Moreover, $h^!\omega^\bullet_W$ is a dualizing complex on $Y$."

This holds for every proper morphism `h`; the scheme `Y` is then Noetherian. -/
@[paper Lan26m "lem:vanishing-finite-models" "(dualizing complex)"]
theorem exists_isDualizingComplex_properShriek_of_isProper (h : Y ⟶ W) [IsProper h] :
    ∃ _ : IsNoetherian Y, ∀ K : quasiCoherentDerivedCategory W,
      IsDualizingComplex K.obj → IsDualizingComplex ((properShriek h).obj K).obj := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian h
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace h
  have : IsNoetherian Y := ⟨⟩
  exact ⟨this, isDualizingComplex_properShriek h⟩

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the dualizing complex.

Source statement: "Moreover, $g^!\omega^\bullet_W$ is a dualizing complex on $V$." -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, dualizing complex)"]
theorem exists_isDualizingComplex_properShriek_fromNormalizationIn [IsIntegral W]
    (hW : IsQuasiExcellentScheme W) {L : CommRingCat.{u}} [_root_.IsReduced L]
    (φ : W.functionField ⟶ L) (hφ : φ.hom.Finite) :
    ∃ _ : IsNoetherian (normalizationIn φ), ∀ K : quasiCoherentDerivedCategory W,
      IsDualizingComplex K.obj →
        IsDualizingComplex ((properShriek (fromNormalizationIn φ)).obj K).obj := by
  have := isFinite_fromNormalizationIn φ hφ hW
  exact exists_isDualizingComplex_properShriek_of_isProper (fromNormalizationIn φ)

end AlgebraicGeometry.Scheme
