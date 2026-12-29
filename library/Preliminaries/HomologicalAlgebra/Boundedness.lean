/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Boundedness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular, coregular and bounded spectral sequences

Stacks, Homological Algebra, Section 12.24: regular, coregular and bounded spectral sequences
(0BDU) and the relations between these conditions (0BDV), for Mathlib's
`CohomologicalSpectralSequence` and the towers `Z_r`, `B_r` of
`Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower`.

Also recorded here are two consequences of a vanishing term: it stays zero on every later page
(`CategoryTheory.SpectralSequence.isZero_page_of_le`), and a spectral sequence with only finitely
many nonzero terms in each total degree on some page has an infinity page at every bidegree
(`CategoryTheory.SpectralSequence.hasPageInfinityAt_of_finite_page`).
-/

@[expose] public section

section

/-!
## Stacks Tag 0BDV

For a spectral sequence `(E_r, d_r)_{r ≥ r₀}` with its towers of cycles `Z_r^{p,q}` and
boundaries `B_r^{p,q}` inside `E_{r₀}^{p,q}` (Stacks 011N, `SpectralSequence.Z` and
`SpectralSequence.B`):

1. the spectral sequence is regular iff for all `p, q` there is an `r = r(p,q)`
   with `Z_r^{p,q} = Z_{r+1}^{p,q} = …`;
2. it is coregular iff for all `p, q` there is an `r = r(p,q)` with
   `B_r^{p,q} = B_{r+1}^{p,q} = …`;
3. it is bounded iff it is both bounded below and bounded above;
4. if it is bounded below, then it is regular;
5. if it is bounded above, then it is coregular.

The first two rest on `Z_add_one_eq_iff` and `B_add_one_eq_iff`, valid for any spectral sequence:
`Z_{r+1} = Z_r` exactly when the differential of `E_r` out of the position vanishes, and
`B_{r+1} = B_r` exactly when the differential into it does.
-/

open CategoryTheory CategoryTheory.Limits

/-- A zero term stays zero on all later pages of a spectral sequence. -/
@[ega "0 11.1.6" "partial"]
public lemma CategoryTheory.SpectralSequence.isZero_page_of_le
    {A : Type*} [Category* A] [Abelian A]
    {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence A c r₀) {r : ℤ} (hr : r₀ ≤ r) (i : ι)
    (h : IsZero ((E.page r hr).X i)) :
    ∀ r' : ℤ, r ≤ r' → ∀ hr' : r₀ ≤ r', IsZero ((E.page r' hr').X i) := by
  intro r' hle
  induction r', hle using Int.leInduction with
  | base => exact fun _ => h
  | succ m hm ih =>
    have hm0 : r₀ ≤ m := hr.trans hm
    exact fun _ => IsZero.of_iso
      (ShortComplex.isZero_homology_of_isZero_X₂ _ (ih hm0))
      (E.iso m (m + 1) i rfl hm0).symm

/-- **A spectral sequence with finitely many nonzero terms in each total degree has an infinity
page everywhere.** It suffices that some one page `r₁` have, in each total degree, only finitely
many nonzero terms: a term that vanishes on page `r₁` vanishes on every later page, so from some
page on all the differentials into, and all the differentials out of, a given bidegree vanish. -/
public lemma CategoryTheory.SpectralSequence.hasPageInfinityAt_of_finite_page
    {A : Type*} [Category* A] [Abelian A]
    {r₀ : ℤ} (E : CohomologicalSpectralSequence A r₀) (r₁ : ℤ) (hr₁ : r₀ ≤ r₁)
    (h : ∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page r₁ hr₁).X (p, n - p))}.Finite)
    (pq : ℤ × ℤ) : E.HasPageInfinityAt pq := by
  obtain ⟨p, q⟩ := pq
  obtain ⟨b₀, hb₀⟩ := (h (p + q - 1)).bddBelow
  obtain ⟨b₁, hb₁⟩ := (h (p + q + 1)).bddAbove
  have hrel : ∀ (r p q p' q' : ℤ),
      (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, q) (p', q') → p' = p + r ∧ q' = q + (1 - r) :=
    fun r p q p' q' h ↦ ⟨by simpa using congrArg _root_.Prod.fst h.symm,
      by simpa using congrArg _root_.Prod.snd h.symm⟩
  have hmem : ∀ n p' q' : ℤ, p' + q' = n → ¬ IsZero ((E.page r₁ hr₁).X (p', q')) →
      p' ∈ {i : ℤ | ¬ IsZero ((E.page r₁ hr₁).X (i, n - i))} := by
    rintro n p' q' rfl hn
    simpa using hn
  refine ⟨⟨max r₁ (p - b₀ + 1), hr₁.trans (le_max_left _ _), ?_⟩,
    ⟨max r₁ (b₁ - p + 1), hr₁.trans (le_max_left _ _), ?_⟩⟩
  · intro r hr
    have hrr₁ : r₁ ≤ r := (le_max_left _ _).trans hr
    have hbr : p - b₀ + 1 ≤ r := (le_max_right _ _).trans hr
    exact
      { le := hr₁.trans hrr₁
        zero := by
          rintro ⟨p', q'⟩
          by_cases hr' : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p', q') (p, q)
          · obtain ⟨h1, h2⟩ := hrel r _ _ _ _ hr'
            have hz : IsZero ((E.page r₁ hr₁).X (p', q')) := by
              by_contra hn
              have := hb₀ (hmem (p + q - 1) p' q' (by omega) hn)
              omega
            exact (SpectralSequence.isZero_page_of_le E hr₁ _ hz r hrr₁
              (hr₁.trans hrr₁)).eq_of_src _ _
          · exact (E.page r).shape _ _ hr' }
  · intro r hr
    have hrr₁ : r₁ ≤ r := (le_max_left _ _).trans hr
    have hbr : b₁ - p + 1 ≤ r := (le_max_right _ _).trans hr
    exact
      { le := hr₁.trans hrr₁
        zero := by
          rintro ⟨p', q'⟩
          by_cases hr' : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, q) (p', q')
          · obtain ⟨h1, h2⟩ := hrel r _ _ _ _ hr'
            have hz : IsZero ((E.page r₁ hr₁).X (p', q')) := by
              by_contra hn
              have := hb₁ (hmem (p + q + 1) p' q' (by omega) hn)
              omega
            exact (SpectralSequence.isZero_page_of_le E hr₁ _ hz r hrr₁
              (hr₁.trans hrr₁)).eq_of_tgt _ _
          · exact (E.page r).shape _ _ hr' }

end
