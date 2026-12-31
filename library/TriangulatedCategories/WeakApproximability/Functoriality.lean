/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Closure
public import TriangulatedCategories.WeakApproximability.Shift

/-!
# Lemma 3.1(3): functoriality of `⟨H⟩^[a,b]`

Lemma 3.1(3) of

  P. Lank, B. Pauwels, *Gluing weak approximability along recollements*:
if `F : T ⥤ T'` is exact, preserves small coproducts and `F(H) ∈ ⟨H'⟩^[c,d]`, then
`F(⟨H⟩^[a,b]) ⊆ ⟨H'⟩^[a+c,b+d]`.

## Main results

* `DCAG.WeakApproximability.envelope_add_map_obj`: Lemma 3.1(3).

## References

* [LP26, Lemma 3.1 (3)]
-/

public section

namespace DCAG.WeakApproximability

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.Triangulated

universe v v2 u u2

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u2} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Lemma 3.1(3)** (`lem:closures3`): an exact functor `G` that preserves small
coproducts and sends `H` into `⟨H'⟩^[c,d]` sends `⟨H⟩^[a,b]` into `⟨H'⟩^[a+c,b+d]`.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] $F(\overline{\langle
H\rangle}^{[a,b]}) \subseteq \overline{\langle H^\prime\rangle}^{[a+c,b+d]}$ for any small coproduct
preserving exact $F\colon \mathcal{T}\to \mathcal{T}^\prime$ and $H^\prime \in \mathcal{T}^\prime$
with $F(H)\in \overline{\langle H^\prime\rangle}^{[c,d]}$. -/
@[paper LP26 "lem:closures3"]
theorem envelope_add_map_obj [HasCoproducts.{v} D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated]
    [∀ (ι : Type v), PreservesColimitsOfShape (Discrete ι) G]
    (H : C) (H' : D) (a b c d : ℤ) (hF : envelope.{v} H' c d (G.obj H)) {X : C}
    (hX : envelope.{v} H a b X) : envelope.{v} H' (a + c) (b + d) (G.obj X) := by
  have := envelope_isClosedUnderColimitsOfShape_discrete H' (a + c) (b + d)
  have := envelope_isTriangulatedClosed₂ H' (a + c) (b + d)
  have := envelope_isStableUnderRetracts H' (a + c) (b + d)
  have : ((envelope.{v} H' (a + c) (b + d)).inverseImage G).IsStableUnderRetracts :=
    ⟨fun r hY ↦ (envelope.{v} H' (a + c) (b + d)).prop_of_retract (r.map G) hY⟩
  refine envelope_le_of_shiftInterval_le H a b
    (Q := (envelope.{v} H' (a + c) (b + d)).inverseImage G) ?_ X hX
  intro Y hY
  obtain ⟨k, hak, hkb, ⟨e⟩⟩ := shiftInterval_iff.mp hY
  exact (envelope.{v} H' (a + c) (b + d)).prop_of_iso
    (G.mapIso e ≪≫ (G.commShiftIso (-k)).app H).symm
    (envelope_mono H' (by lia) (by lia) _ (map_shift_envelope H' c d (-k) hF))

end DCAG.WeakApproximability
