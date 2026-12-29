/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/ConvergenceNat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity

/-!
# The infinity page under reindexing and start-page shift

`CochainComplex.Filtered.nonempty_pageInfinityIso_gr` identifies the infinity page of
the spectral sequence of a filtered complex with the associated graded of the filtration induced
on cohomology, for a `CategoryTheory.CohomologicalSpectralSequence C 0`, i.e. a spectral sequence
indexed by `ℤ × ℤ` and starting at the page `0`.  The consumers of that identification -- the
filtered abutment data of [Stacks, Tag 01F2] and [Stacks, Tag 01F6] -- ask for a
`CategoryTheory.CohomologicalSpectralSequenceNat C 2`, indexed by `ℕ × ℕ` and starting at the page
`2`.  `CategoryTheory.SpectralSequence.natRestrict` performs the reindexing and
`CategoryTheory.SpectralSequence.shiftStart` the start-page shift; this file shows that both
transport `pageInfinity`.

Both transports go through `SpectralSequence.pageInfinityIso` at a page `r` large enough for both
sequences, where the page objects agree **on the nose**: `natRestrict` has
`X pq = X (ComplexShape.natEmb pq)` and `shiftStart` has `page r = page r` by definition, so the
only content is the bookkeeping of `HasEdgeMonoAtFrom`/`HasEdgeEpiAtFrom` at that page.  This is
the same phenomenon as
`CategoryTheory.SpectralSequence.natRestrictE₂Comp_pageTwoIso`, which is an
`Iso.refl` because page `2` at `(p, q) : ℕ × ℕ` is page `2` at `((p : ℤ), (q : ℤ))`.

## Main definitions

* `CategoryTheory.SpectralSequence.shiftStart`: a spectral sequence starting at `r₀`, read as one
  starting at any `r₁ ≥ r₀`.  It is an `abbrev`, so that the pages of the shifted sequence are
  transparently the pages of the original one.

## Main results

* `CategoryTheory.SpectralSequence.shiftStart_pageInfinityIso`: the infinity page is unchanged by
  a start-page shift.

## Implementation notes

The direction of the edge-vanishing transports is worth recording, because only one direction is
available.  `HasEdgeMonoAt pq r` quantifies over the *sources* of differentials into `pq`; the
restriction to `ℕ × ℕ` has fewer sources, so ambient vanishing implies restricted vanishing and
not conversely.  Likewise `HasEdgeMonoAt pq r` for `shiftStart` carries the weaker side condition
`r₁ ≤ r` in place of `r₀ ≤ r`, so the ambient statement implies the shifted one.  Both transports
therefore take their hypothesis on the *ambient* sequence, which is the side on which the
convergence results for filtered complexes, such as
`CochainComplex.Filtered.nonempty_pageInfinityIso_gr`, are stated.

`hasPageInfinityAt_of_isFirstQuadrant` holds at every bidegree of `ℤ × ℤ` and not only in the
first quadrant, because the two vanishing arguments look at a *neighbour* of the bidegree: the
differentials into `x` on the page `r` come from `(x.1 - r, x.2 - 1 + r)`, whose first coordinate
is negative once `x.1 < r`, and those out of `x` land in `(x.1 + r, x.2 + 1 - r)`, whose second
coordinate is negative once `x.2 + 1 < r`.  Neither needs `x` itself to lie in the first quadrant.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 01F6](https://stacks.math.columbia.edu/tag/01F6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite ComplexShape

namespace CategoryTheory.SpectralSequence

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Shifting the start page -/

section ShiftStart

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}

/-- **A spectral sequence starting at `r₀`, read as one starting at `r₁ ≥ r₀`.**  Nothing is
discarded: the pages and the page-turn isomorphisms are those of the original sequence, only the
range of admissible page indices is narrowed.

This is an `abbrev` on purpose: statements about the pages of the shifted sequence have to be
provable by statements about the pages of the original one, so the shift must be transparent to
the unifier. -/
abbrev shiftStart (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) : SpectralSequence C c r₁ where
  page r hr := E.page r (h.trans hr)
  iso r r' pq hrr' hr := E.iso r r' pq hrr' (h.trans hr)

/-- The pages of a start-shifted spectral sequence are the pages of the original one. -/
@[simp]
lemma shiftStart_page (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (r : ℤ) (hr : r₁ ≤ r) :
    (E.shiftStart h).page r hr = E.page r (h.trans hr) :=
  rfl

/-- Vanishing of the differentials into `pq` on the page `r` transports to a start-shifted
spectral sequence, as soon as `r` is an admissible page there. -/
lemma shiftStart_hasEdgeMonoAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ) (r : ℤ)
    (hr : r₁ ≤ r) [E.HasEdgeMonoAt pq r] :
    (E.shiftStart h).HasEdgeMonoAt pq r where
  le := hr
  zero pq' := E.d_eq_zero_of_hasEdgeMonoAt pq' pq r

/-- Vanishing of the differentials out of `pq` on the page `r` transports to a start-shifted
spectral sequence, as soon as `r` is an admissible page there. -/
lemma shiftStart_hasEdgeEpiAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ) (r : ℤ)
    (hr : r₁ ≤ r) [E.HasEdgeEpiAt pq r] :
    (E.shiftStart h).HasEdgeEpiAt pq r where
  le := hr
  zero pq' := E.d_eq_zero_of_hasEdgeEpiAt pq pq' r

/-- **A start-shifted spectral sequence stabilises wherever the original one does.**  The page
from which the differentials vanish is pushed up to `max r₁ r`, which is admissible on both
sides. -/
instance shiftStart_hasPageInfinityAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ)
    [E.HasPageInfinityAt pq] :
    (E.shiftStart h).HasPageInfinityAt pq where
  nonempty_hasEdgeMonoSet := by
    obtain ⟨r, hr⟩ := E.nonempty_hasEdgeMonoSet pq
    refine ⟨max r₁ r, le_max_left _ _, fun r' hr' => ?_⟩
    have := hr.2 r' ((le_max_right _ _).trans hr')
    exact shiftStart_hasEdgeMonoAt E h pq r' ((le_max_left _ _).trans hr')
  nonempty_hasEdgeEpiSet := by
    obtain ⟨r, hr⟩ := E.nonempty_hasEdgeEpiSet pq
    refine ⟨max r₁ r, le_max_left _ _, fun r' hr' => ?_⟩
    have := hr.2 r' ((le_max_right _ _).trans hr')
    exact shiftStart_hasEdgeEpiAt E h pq r' ((le_max_left _ _).trans hr')

/-- **The infinity page is unchanged by a start-page shift, read at a supplied page `r`.**  Both
sides are the page `E_r^{pq}`, where the page objects agree by definition of `shiftStart`.

The page is an argument rather than a choice, and that is the whole point: a page chosen at each
spectral sequence separately serves no comparison *between* two of them, because
`CategoryTheory.SpectralSequence.Hom.mapPageInfinity_eq` computes the map induced on the infinity
pages on a *single* page.  This is the same device as
`CochainComplex.Filtered.IsStableFrom` one level down, and it is what
`shiftStart_pageInfinityIsoAt_naturality` needs.  `shiftStart_pageInfinityIso` is this
definition at the page `max (E.rMin pq) ((E.shiftStart h).rMin pq)`. -/
def shiftStart_pageInfinityIsoAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ) (r : ℤ)
    [E.HasPageInfinityAt pq] [E.HasEdgeMonoAtFrom pq r] [E.HasEdgeEpiAtFrom pq r]
    [(E.shiftStart h).HasEdgeMonoAtFrom pq r] [(E.shiftStart h).HasEdgeEpiAtFrom pq r] :
    (E.shiftStart h).pageInfinity pq ≅ E.pageInfinity pq :=
  (E.shiftStart h).pageInfinityIso pq r ≪≫ (E.pageInfinityIso pq r).symm

/-- **The infinity page is unchanged by a start-page shift.**  Both sides are the common page
`E_r^{pq}` for `r` beyond the stabilisation point of either sequence, where the page objects agree
by definition of `shiftStart`.

This is `shiftStart_pageInfinityIsoAt` at the page `max (E.rMin pq) ((E.shiftStart h).rMin pq)`,
so that there is one comparison and not two. -/
def shiftStart_pageInfinityIso (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ)
    [E.HasPageInfinityAt pq] :
    (E.shiftStart h).pageInfinity pq ≅ E.pageInfinity pq :=
  letI r := max (E.rMin pq) ((E.shiftStart h).rMin pq)
  haveI : E.HasEdgeMonoAtFrom pq r := E.hasEdgeMonoAtFrom_of_GE _ _ _ (le_max_left _ _)
  haveI : E.HasEdgeEpiAtFrom pq r := E.hasEdgeEpiAtFrom_of_GE _ _ _ (le_max_left _ _)
  haveI : (E.shiftStart h).HasEdgeMonoAtFrom pq r :=
    (E.shiftStart h).hasEdgeMonoAtFrom_of_GE _ _ _ (le_max_right _ _)
  haveI : (E.shiftStart h).HasEdgeEpiAtFrom pq r :=
    (E.shiftStart h).hasEdgeEpiAtFrom_of_GE _ _ _ (le_max_right _ _)
  shiftStart_pageInfinityIsoAt E h pq r

end ShiftStart

end CategoryTheory.SpectralSequence

end
