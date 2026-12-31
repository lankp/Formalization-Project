/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.GluedNormalization

/-!
# Compactness of the normalized generator

For a recollement `D_Z → D → D_U`, a compact object `G'` of `D` and a compact object `G_U` of `D_U`,
the object `G'[m] ⊕ j_!G_U` is compact ([LP26, Lemma 4.3 (2)]).  It is the *normalized generator*
used to glue weak approximability.

## Main results

* `DCAG.WeakApproximability.isCompactAb_normalizedGenerator`: `G'[m] ⊕ j_!G_U` is compact.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

public section

namespace DCAG.WeakApproximability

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

/-- **Compactness of the normalized generator** ([LP26, Lemma 4.3 (2)]).  Compactness of `G'` and
`G_U` implies
compactness of the normalized generator `G'[m] ⊞ j_!G_U`. -/
theorem isCompactAb_normalizedGenerator (R : Recollement DZ D DU)
    (G' : D) (GU : DU) (m : ℤ)
    (hG'compact : IsCompactAb.{v} G') (hGUcompact : IsCompactAb.{v} GU) :
    IsCompactAb.{v} (G'⟦m⟧ ⊞ R.jShriek.obj GU) :=
  isCompactAb_biprod (isCompactAb_shift G' m hG'compact)
    (recollement_jShriek_compact R hGUcompact)

end Recollement

end DCAG.WeakApproximability

