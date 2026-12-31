/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Cech/OrderedIndexing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Preliminaries.CommutativeAlgebra.Cech.Substrate

/-!
# Subsets and strictly increasing tuples

A Čech cochain of degree `p` for a covering by `r` sets is indexed by the subsets of `Fin r` with
`p + 1` elements, or by the strictly increasing maps `Fin (p + 1) → Fin r`.  This file compares the
differentials.

## Main results

* `Cech.card_filter_lt_orderEmbOfFin`: exactly `j` elements of a subset lie below its `j`-th
  smallest element.
* `Cech.cechSign_orderEmbOfFin`: the Čech sign of the `j`-th smallest element is `(-1) ^ j`.
* `Cech.orderEmbOfFin_erase`: removing the `j`-th smallest element omits the `j`-th entry of the
  tuple.

## References

* [Stacks Project, Tag 01FJ](https://stacks.math.columbia.edu/tag/01FJ)
* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
-/

@[expose] public section

open Finset

namespace Cech

variable {r : ℕ}

/-- Exactly `j` elements of a subset lie strictly below its `j`-th smallest element. -/
theorem card_filter_lt_orderEmbOfFin (S : Finset (Fin r)) {p : ℕ} (h : S.card = p + 1)
    (j : Fin (p + 1)) :
    (S.filter (· < S.orderEmbOfFin h j)).card = (j : ℕ) := by
  classical
  have himg : S.filter (· < S.orderEmbOfFin h j)
      = Finset.image (S.orderEmbOfFin h) (Finset.Iio j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hr : x ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin S h]
        exact hx.1
      obtain ⟨k, rfl⟩ := hr
      exact ⟨k, (S.orderEmbOfFin h).lt_iff_lt.1 hx.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨S.orderEmbOfFin_mem h k, (S.orderEmbOfFin h).strictMono hk⟩
  rw [himg, Finset.card_image_of_injective _ (S.orderEmbOfFin h).injective, Fin.card_Iio]

/-- The Čech sign at the `j`-th smallest element of a subset is `(-1) ^ j`. -/
theorem cechSign_orderEmbOfFin (S : Finset (Fin r)) {p : ℕ} (h : S.card = p + 1)
    (j : Fin (p + 1)) :
    cechSign S (S.orderEmbOfFin h j) = (-1 : ℤ) ^ (j : ℕ) := by
  rw [cechSign, card_filter_lt_orderEmbOfFin S h j]

/-- The increasing tuple of a subset without its `j`-th smallest element is the tuple of the subset
without its `j`-th entry. -/
theorem orderEmbOfFin_erase (S : Finset (Fin r)) {p : ℕ} (h : S.card = p + 1)
    (j : Fin (p + 1)) (h' : (S.erase (S.orderEmbOfFin h j)).card = p) :
    ⇑((S.erase (S.orderEmbOfFin h j)).orderEmbOfFin h')
      = (S.orderEmbOfFin h) ∘ j.succAbove :=
  (Finset.orderEmbOfFin_unique h'
    (fun k ↦ Finset.mem_erase.2
      ⟨fun hcon ↦ Fin.succAbove_ne j k ((S.orderEmbOfFin h).injective hcon),
        S.orderEmbOfFin_mem h _⟩)
    ((S.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j))).symm

end Cech
