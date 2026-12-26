/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.GluedNormalization

/-!
# Vanishing of positive morphisms between compact objects

Let `C` be a pretriangulated category.  If `G` classically generates the compact objects of `C` and
`Hom(G, G⟦n⟧) = 0` for `n ≫ 0`, then `Hom(X, Y⟦n⟧) = 0` for all compact `X`, `Y` and `n ≫ 0`: the
vanishing passes to the thick envelope of `G` in each variable.  For `D_qc` of a quasi-compact
quasi-separated algebraic space the conclusion is [LP26, Lemma 5.5] (`lem:compact_ext_vanishing`),
applied to `X ⊕ Y`.

## Main definitions

* `FourierMukai.WeakApproximability.CompactHomZeroAtTop`: `Hom(X, Y⟦n⟧) = 0` for all compact `X`,
  `Y` and `n ≫ 0`.

## Main results

* `FourierMukai.WeakApproximability.compactHomZeroAtTop_of_isClassicalGeneratorOnCompacts`: the
  statement above.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `Hom(X, Y⟦n⟧) = 0` for all compact objects `X`, `Y` of `C` and all `n ≫ 0`. -/
def CompactHomZeroAtTop (C : Type u) [Category.{v} C] [HasShift C ℤ] [Preadditive C] : Prop :=
  ∀ X Y : C, IsCompactAb.{v} X → IsCompactAb.{v} Y → EventuallyHomZero X Y

/-- If `G` classically generates the compact objects and `Hom(G, G⟦n⟧) = 0` for `n ≫ 0`, then
`Hom(X, Y⟦n⟧) = 0` for all compact `X`, `Y` and `n ≫ 0`. -/
theorem compactHomZeroAtTop_of_isClassicalGeneratorOnCompacts {G : C}
    (hG : EventuallyHomZero G G) (hgen : IsClassicalGeneratorOnCompacts.{v} G) :
    CompactHomZeroAtTop C := by
  intro X Y hX hY
  exact eventuallyHomZero_of_compact hG hgen hX hY

end FourierMukai.WeakApproximability
