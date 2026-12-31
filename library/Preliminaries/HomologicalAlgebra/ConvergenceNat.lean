/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/ConvergenceNat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity

/-!
# A spectral sequence read from a later page

## Main definitions

* `CategoryTheory.SpectralSequence.shiftStart`: a spectral sequence read from a later page.
* `CategoryTheory.SpectralSequence.shiftStartPageInfinityIso`: its infinity page is that of the
  original one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite ComplexShape

namespace CategoryTheory.SpectralSequence

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section ShiftStart

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}

/-- The spectral sequence `E`, which starts at the page `r₀`, read from the page `r₁ ≥ r₀`.
Reducible, so that its pages are seen to be those of `E`. -/
abbrev shiftStart (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) : SpectralSequence C c r₁ where
  page r hr := E.page r (h.trans hr)
  iso r r' pq hrr' hr := E.iso r r' pq hrr' (h.trans hr)

/-- The pages of `E.shiftStart h` are those of `E`. -/
@[simp]
lemma shiftStart_page (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (r : ℤ) (hr : r₁ ≤ r) :
    (E.shiftStart h).page r hr = E.page r (h.trans hr) :=
  rfl

/-- If the differentials of `E` into `pq` on the page `r` vanish, then so do those of
`E.shiftStart h`. -/
lemma shiftStart_hasEdgeMonoAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ) (r : ℤ)
    (hr : r₁ ≤ r) [E.HasEdgeMonoAt pq r] :
    (E.shiftStart h).HasEdgeMonoAt pq r where
  le := hr
  zero pq' := E.d_eq_zero_of_hasEdgeMonoAt pq' pq r

/-- If the differentials of `E` from `pq` on the page `r` vanish, then so do those of
`E.shiftStart h`. -/
lemma shiftStart_hasEdgeEpiAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ) (r : ℤ)
    (hr : r₁ ≤ r) [E.HasEdgeEpiAt pq r] :
    (E.shiftStart h).HasEdgeEpiAt pq r where
  le := hr
  zero pq' := E.d_eq_zero_of_hasEdgeEpiAt pq pq' r

/-- If `E` has an infinity page at `pq`, then so has `E.shiftStart h`. -/
instance shiftStart_hasPageInfinityAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ)
    [E.HasPageInfinityAt pq] :
    (E.shiftStart h).HasPageInfinityAt pq where
  nonempty_hasEdgeMonoSet := by
    obtain ⟨r, hr⟩ := E.nonempty_hasEdgeMonoSet pq
    refine ⟨max r₁ r, le_max_left _ _, fun r' hr' ↦ ?_⟩
    have := hr.2 r' ((le_max_right _ _).trans hr')
    exact shiftStart_hasEdgeMonoAt E h pq r' ((le_max_left _ _).trans hr')
  nonempty_hasEdgeEpiSet := by
    obtain ⟨r, hr⟩ := E.nonempty_hasEdgeEpiSet pq
    refine ⟨max r₁ r, le_max_left _ _, fun r' hr' ↦ ?_⟩
    have := hr.2 r' ((le_max_right _ _).trans hr')
    exact shiftStart_hasEdgeEpiAt E h pq r' ((le_max_left _ _).trans hr')

/-- The isomorphism between the infinity pages of `E.shiftStart h` and `E` given by their common
page `r`, for `r` large enough. -/
def shiftStartPageInfinityIsoAt (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ) (r : ℤ)
    [E.HasPageInfinityAt pq] [E.HasEdgeMonoAtFrom pq r] [E.HasEdgeEpiAtFrom pq r]
    [(E.shiftStart h).HasEdgeMonoAtFrom pq r] [(E.shiftStart h).HasEdgeEpiAtFrom pq r] :
    (E.shiftStart h).pageInfinity pq ≅ E.pageInfinity pq :=
  (E.shiftStart h).pageInfinityIso pq r ≪≫ (E.pageInfinityIso pq r).symm

/-- The infinity page of `E.shiftStart h` is isomorphic to that of `E`. -/
def shiftStartPageInfinityIso (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) (pq : κ)
    [E.HasPageInfinityAt pq] :
    (E.shiftStart h).pageInfinity pq ≅ E.pageInfinity pq :=
  letI r := max (E.rMin pq) ((E.shiftStart h).rMin pq)
  haveI : E.HasEdgeMonoAtFrom pq r := E.hasEdgeMonoAtFrom_of_GE _ _ _ (le_max_left _ _)
  haveI : E.HasEdgeEpiAtFrom pq r := E.hasEdgeEpiAtFrom_of_GE _ _ _ (le_max_left _ _)
  haveI : (E.shiftStart h).HasEdgeMonoAtFrom pq r :=
    (E.shiftStart h).hasEdgeMonoAtFrom_of_GE _ _ _ (le_max_right _ _)
  haveI : (E.shiftStart h).HasEdgeEpiAtFrom pq r :=
    (E.shiftStart h).hasEdgeEpiAtFrom_of_GE _ _ _ (le_max_right _ _)
  shiftStartPageInfinityIsoAt E h pq r

end ShiftStart

end CategoryTheory.SpectralSequence
