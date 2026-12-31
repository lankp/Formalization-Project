/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/Boundedness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Vanishing terms of a spectral sequence

## Main results

* `CategoryTheory.SpectralSequence.isZero_page_of_le`: a zero term of a page is zero on all later
  pages.
* `CategoryTheory.SpectralSequence.hasPageInfinityAt_of_finite_page`: a spectral sequence with
  finitely many nonzero terms in each total degree has an infinity page.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/-- A zero term of a page of a spectral sequence is zero on every later page. -/
@[ega "0 11.1.6" "partial"]
lemma CategoryTheory.SpectralSequence.isZero_page_of_le
    {A : Type*} [Category* A] [Abelian A]
    {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence A c r₀) {r : ℤ} (hr : r₀ ≤ r) (i : ι)
    (h : IsZero ((E.page r hr).X i)) :
    ∀ r' : ℤ, r ≤ r' → ∀ hr' : r₀ ≤ r', IsZero ((E.page r' hr').X i) := by
  intro r' hle
  induction r', hle using Int.leInduction with
  | base => exact fun _ ↦ h
  | succ m hm ih =>
    have hm0 : r₀ ≤ m := hr.trans hm
    exact fun _ ↦ IsZero.of_iso
      (ShortComplex.isZero_homology_of_isZero_X₂ _ (ih hm0))
      (E.iso m (m + 1) i rfl hm0).symm

/-- A spectral sequence one of whose pages has only finitely many nonzero terms in each total
degree has an infinity page. -/
lemma CategoryTheory.SpectralSequence.hasPageInfinityAt_of_finite_page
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
  refine ⟨⟨max r₁ (p - b₀ + 1), hr₁.trans (le_max_left _ _), fun r hr ↦ ?_⟩,
    ⟨max r₁ (b₁ - p + 1), hr₁.trans (le_max_left _ _), fun r hr ↦ ?_⟩⟩
  · have hrr₁ : r₁ ≤ r := (le_max_left _ _).trans hr
    refine ⟨hr₁.trans hrr₁, fun ⟨p', q'⟩ ↦ ?_⟩
    by_cases hr' : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p', q') (p, q)
    · refine (E.isZero_page_of_le hr₁ _ (by_contra fun hn ↦ ?_) r hrr₁ _).eq_of_src _ _
      have := hrel r _ _ _ _ hr'
      have := hb₀ (hmem (p + q - 1) p' q' (by lia) hn)
      lia
    · exact (E.page r).shape _ _ hr'
  · have hrr₁ : r₁ ≤ r := (le_max_left _ _).trans hr
    refine ⟨hr₁.trans hrr₁, fun ⟨p', q'⟩ ↦ ?_⟩
    by_cases hr' : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, q) (p', q')
    · refine (E.isZero_page_of_le hr₁ _ (by_contra fun hn ↦ ?_) r hrr₁ _).eq_of_tgt _ _
      have := hrel r _ _ _ _ hr'
      have := hb₁ (hmem (p + q + 1) p' q' (by lia) hn)
      lia
    · exact (E.page r).shape _ _ hr'
