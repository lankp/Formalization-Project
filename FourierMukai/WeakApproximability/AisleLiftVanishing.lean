/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.GluedNormalization

/-!
# Compactness of the normalized generator

For a recollement `D_Z → D → D_U`, a compact object `G'` of `D` and a compact object `G_U` of `D_U`,
the normalized generator `G'[m] ⊕ j_!G_U` of [LP26, Lemma 4.3] is compact.

## Main results

* `FourierMukai.WeakApproximability.isCompactAb_normalizedGenerator`: Lemma 4.3(2), compactness
  part.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u

section Recollement

universe uZ uD uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- **Lemma 4.3(2), compactness part.** Compactness of `G'` and `G_U` implies
compactness of the normalized generator `G'[m] ⊞ j_!G_U`.  The three
categories have the common hom universe `v`, as required by `IsCompactAb`. -/
theorem isCompactAb_normalizedGenerator (R : Recollement DZ D DU)
    (G' : D) (GU : DU) (m : ℤ)
    [HasBinaryBiproduct (G'⟦m⟧) (R.jShriek.obj GU)]
    (hG'compact : IsCompactAb.{v} G') (hGUcompact : IsCompactAb.{v} GU) :
    IsCompactAb.{v} (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
  isCompactAb_biprod (isCompactAb_shift G' m hG'compact)
    (recollement_jShriek_compact R hGUcompact)

end Recollement

end FourierMukai.WeakApproximability

