/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Renumbering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity

/-!
# Renumbering a spectral sequence

The change of bidegree `(i, j) ↦ (-j, i + 2j)` maps the page `r` of the usual numbering to the
page `r - 1` of the numbering by a canonical filtration.

## Main definitions

* `CategoryTheory.SpectralSequence.truncationRenumber`: the spectral sequence starting at the
  second page given by one starting at the first page.
* `CategoryTheory.SpectralSequence.truncationRenumberPageInfinityIso`: the isomorphism between the
  infinity pages.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

/-- The change of bidegree `(i, j) ↦ (-j, i + 2j)`. -/
def truncationRenumberingEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun ij := (-ij.2, ij.1 + 2 * ij.2)
  invFun pq := (2 * pq.1 + pq.2, -pq.1)
  left_inv ij := by ext <;> dsimp <;> lia
  right_inv pq := by ext <;> dsimp <;> lia

/-- The change of bidegree maps the differentials of the page `r` to those of the page `r - 1`. -/
lemma truncationRenumberingEquiv_rel (r : ℤ) (ij ij' : ℤ × ℤ) :
    (ComplexShape.up' (r, 1 - r)).Rel ij ij' ↔
      (ComplexShape.up' (r - 1, 1 - (r - 1))).Rel
        (truncationRenumberingEquiv ij) (truncationRenumberingEquiv ij') := by
  change ij + (r, 1 - r) = ij' ↔ _ + (r - 1, 1 - (r - 1)) = _
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, truncationRenumberingEquiv,
    Equiv.coe_fn_mk]
  lia

/-- The change of bidegree as an embedding of the complex shape of the page `r` into that of the
page `r - 1`. -/
def truncationRenumberingEmbedding (r : ℤ) :
    (ComplexShape.up' (r, 1 - r)).Embedding
      (ComplexShape.up' (r - 1, 1 - (r - 1))) :=
  ComplexShape.Embedding.mk' _ _ truncationRenumberingEquiv
    truncationRenumberingEquiv.injective (truncationRenumberingEquiv_rel r)

/-- The embedding `truncationRenumberingEmbedding r` preserves and reflects the relations of the
complex shapes. -/
instance truncationRenumberingEmbedding_isRelIff (r : ℤ) :
    (truncationRenumberingEmbedding r).IsRelIff := by
  dsimp [truncationRenumberingEmbedding]
  infer_instance

/-- The renumbering of a spectral sequence `E` that starts at the first page: its term `(i, j)` on
the page `r` is the term `(-j, i + 2j)` of `E` on the page `r - 1`. -/
def truncationRenumber {C : Type*} [Category* C] [Abelian C]
    (E : CohomologicalSpectralSequence C 1) :
    CohomologicalSpectralSequence C 2 := by
  refine
    { page := fun r hr ↦ (E.page (r - 1) (by lia)).restriction
        (truncationRenumberingEmbedding r)
      iso := fun r r' ij hrr' hr ↦ ?_ }
  exact (E.page (r - 1) (by lia)).restrictionHomologyIso
      (truncationRenumberingEmbedding r)
      (ij - (r, 1 - r)) ij (ij + (r, 1 - r))
      (ComplexShape.prev_eq' _ (sub_add_cancel _ _)) (ComplexShape.next_eq' _ rfl) rfl rfl rfl
      (ComplexShape.prev_eq' _ ((truncationRenumberingEmbedding r).rel (sub_add_cancel _ _)))
      (ComplexShape.next_eq' _ ((truncationRenumberingEmbedding r).rel rfl)) ≪≫
    E.iso (r - 1) (r' - 1) (truncationRenumberingEquiv ij) (by lia) (by lia)

section PageInfinity

variable {C : Type*} [Category* C] [Abelian C] (E : CohomologicalSpectralSequence C 1)

/-- If the differentials of `E` into `(-j, i + 2j)` on the page `r - 1` are zero, then so are
those of the renumbering into `(i, j)` on the page `r`. -/
lemma truncationRenumber_hasEdgeMonoAt (i j r : ℤ) (hr : 2 ≤ r)
    [E.HasEdgeMonoAt (-j, i + 2 * j) (r - 1)] :
    (truncationRenumber E).HasEdgeMonoAt (i, j) r where
  le := hr
  zero ij' := E.d_eq_zero_of_hasEdgeMonoAt (-ij'.2, ij'.1 + 2 * ij'.2) (-j, i + 2 * j) (r - 1)

/-- If the differentials of `E` from `(-j, i + 2j)` on the page `r - 1` are zero, then so are
those of the renumbering from `(i, j)` on the page `r`. -/
lemma truncationRenumber_hasEdgeEpiAt (i j r : ℤ) (hr : 2 ≤ r)
    [E.HasEdgeEpiAt (-j, i + 2 * j) (r - 1)] :
    (truncationRenumber E).HasEdgeEpiAt (i, j) r where
  le := hr
  zero ij' := E.d_eq_zero_of_hasEdgeEpiAt (-j, i + 2 * j) (-ij'.2, ij'.1 + 2 * ij'.2) (r - 1)

/-- If `E` has an infinity page at `(-j, i + 2j)`, then so has its renumbering at `(i, j)`. -/
instance truncationRenumber_hasPageInfinityAt (i j : ℤ) [E.HasPageInfinityAt (-j, i + 2 * j)] :
    (truncationRenumber E).HasPageInfinityAt (i, j) where
  nonempty_hasEdgeMonoSet := by
    obtain ⟨r, hr⟩ := E.nonempty_hasEdgeMonoSet (-j, i + 2 * j)
    refine ⟨max 2 (r + 1), le_max_left _ _, fun r' hr' ↦ ?_⟩
    have h : r + 1 ≤ r' := (le_max_right 2 (r + 1)).trans hr'
    have := hr.2 (r' - 1) (by lia)
    exact truncationRenumber_hasEdgeMonoAt E i j r' ((le_max_left 2 (r + 1)).trans hr')
  nonempty_hasEdgeEpiSet := by
    obtain ⟨r, hr⟩ := E.nonempty_hasEdgeEpiSet (-j, i + 2 * j)
    refine ⟨max 2 (r + 1), le_max_left _ _, fun r' hr' ↦ ?_⟩
    have h : r + 1 ≤ r' := (le_max_right 2 (r + 1)).trans hr'
    have := hr.2 (r' - 1) (by lia)
    exact truncationRenumber_hasEdgeEpiAt E i j r' ((le_max_left 2 (r + 1)).trans hr')

/-- The term `(i, j)` of the renumbering on the page `r` is the term `(-j, i + 2j)` of `E` on the
page `s = r - 1`. -/
def truncationRenumberPageXIso (i j r s : ℤ) (hr : 2 ≤ r) (hs : 1 ≤ s) (hrs : r - 1 = s) :
    ((truncationRenumber E).page r hr).X (i, j) ≅ (E.page s hs).X (-j, i + 2 * j) :=
  eqToIso (by subst hrs; rfl)

/-- The isomorphism between the infinity pages of the renumbering at `(i, j)` and of `E` at
`(-j, i + 2j)` given by the pages `r` and `s = r - 1`, for `r` large enough. -/
def truncationRenumberPageInfinityIsoAt (i j r s : ℤ) (hr : 2 ≤ r) (hs : 1 ≤ s) (hrs : r - 1 = s)
    [E.HasPageInfinityAt (-j, i + 2 * j)]
    [E.HasEdgeMonoAtFrom (-j, i + 2 * j) s] [E.HasEdgeEpiAtFrom (-j, i + 2 * j) s]
    [(truncationRenumber E).HasPageInfinityAt (i, j)]
    [(truncationRenumber E).HasEdgeMonoAtFrom (i, j) r]
    [(truncationRenumber E).HasEdgeEpiAtFrom (i, j) r] :
    (truncationRenumber E).pageInfinity (i, j) ≅ E.pageInfinity (-j, i + 2 * j) :=
  (truncationRenumber E).pageInfinityIso (i, j) r ≪≫
    truncationRenumberPageXIso E i j r s hr hs hrs ≪≫
    (E.pageInfinityIso (-j, i + 2 * j) s).symm

/-- The infinity page of the renumbering at `(i, j)` is isomorphic to that of `E` at
`(-j, i + 2j)`. -/
def truncationRenumberPageInfinityIso (i j : ℤ) [E.HasPageInfinityAt (-j, i + 2 * j)] :
    (truncationRenumber E).pageInfinity (i, j) ≅ E.pageInfinity (-j, i + 2 * j) :=
  letI s : ℤ := max 1 (max (E.rMin (-j, i + 2 * j)) ((truncationRenumber E).rMin (i, j) - 1))
  haveI hs : (1 : ℤ) ≤ s := le_max_left _ _
  haveI hsM : E.rMin (-j, i + 2 * j) ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  haveI hsR : (truncationRenumber E).rMin (i, j) - 1 ≤ s :=
    (le_max_right _ _).trans (le_max_right _ _)
  haveI : E.HasEdgeMonoAtFrom (-j, i + 2 * j) s :=
    E.hasEdgeMonoAtFrom_of_GE (-j, i + 2 * j) (E.rMin (-j, i + 2 * j)) s hsM
  haveI : E.HasEdgeEpiAtFrom (-j, i + 2 * j) s :=
    E.hasEdgeEpiAtFrom_of_GE (-j, i + 2 * j) (E.rMin (-j, i + 2 * j)) s hsM
  haveI : (truncationRenumber E).HasEdgeMonoAtFrom (i, j) (s + 1) :=
    (truncationRenumber E).hasEdgeMonoAtFrom_of_GE (i, j)
      ((truncationRenumber E).rMin (i, j)) (s + 1) (by lia)
  haveI : (truncationRenumber E).HasEdgeEpiAtFrom (i, j) (s + 1) :=
    (truncationRenumber E).hasEdgeEpiAtFrom_of_GE (i, j)
      ((truncationRenumber E).rMin (i, j)) (s + 1) (by lia)
  truncationRenumberPageInfinityIsoAt E i j (s + 1) s (by lia) hs (by lia)

end PageInfinity

end CategoryTheory.SpectralSequence
