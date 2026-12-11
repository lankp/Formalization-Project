/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Restriction along a surjective embedding of complex shapes

An embedding of complex shapes `e : c.Embedding c'` that is surjective and satisfies
`e.IsRelIff` commutes with `prev` and `next`, so restriction along it identifies the homology of
a complex in each degree with that of its restriction.  In particular restriction along `e`
preserves and reflects quasi-isomorphisms.

## Main results

* `ComplexShape.Embedding.prev_f_of_surjective`, `ComplexShape.Embedding.next_f_of_surjective`:
  `e.f` commutes with `prev` and `next`.
* `HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective`: `restrictionMap φ e` is a
  quasi-isomorphism if and only if `φ` is.
-/

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- A surjective embedding of complex shapes commutes with `prev`. -/
lemma prev_f_of_surjective (e : c.Embedding c') [e.IsRelIff]
    (he : Function.Surjective e.f) {i j : ι} (hij : c.prev j = i) :
    c'.prev (e.f j) = e.f i := by
  by_cases h : c'.Rel (c'.prev (e.f j)) (e.f j)
  · obtain ⟨p, hp⟩ := he (c'.prev (e.f j))
    have hprel : c.Rel p j := (e.rel_iff p j).1 (by rwa [hp])
    have hp' : c.prev j = p := c.prev_eq' hprel
    calc
      c'.prev (e.f j) = e.f p := hp.symm
      _ = e.f i := by rw [← hp', hij]
  · have hf : c'.prev (e.f j) = e.f j := c'.prev_eq_self _ h
    have hc : ∀ k, ¬ c.Rel k j := by
      intro k hk
      have hk' := e.rel hk
      exact h (by simpa only [c'.prev_eq' hk'] using hk')
    have hs : c.prev j = j := c.prev_eq_self j (hc _)
    rw [← hij, hs]
    exact hf

/-- A surjective embedding of complex shapes commutes with `next`. -/
lemma next_f_of_surjective (e : c.Embedding c') [e.IsRelIff]
    (he : Function.Surjective e.f) {j k : ι} (hjk : c.next j = k) :
    c'.next (e.f j) = e.f k := by
  by_cases h : c'.Rel (e.f j) (c'.next (e.f j))
  · obtain ⟨p, hp⟩ := he (c'.next (e.f j))
    have hprel : c.Rel j p := (e.rel_iff j p).1 (by rwa [hp])
    have hp' : c.next j = p := c.next_eq' hprel
    calc
      c'.next (e.f j) = e.f p := hp.symm
      _ = e.f k := by rw [← hp', hjk]
  · have hf : c'.next (e.f j) = e.f j := c'.next_eq_self _ h
    have hc : ∀ k, ¬ c.Rel j k := by
      intro k hk
      have hk' := e.rel hk
      exact h (by simpa only [c'.next_eq' hk'] using hk')
    have hs : c.next j = j := c.next_eq_self j (hc _)
    rw [← hjk, hs]
    exact hf

end ComplexShape.Embedding

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Abelian C]
variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
variable {K L : HomologicalComplex C c'} (φ : K ⟶ L) (e : c.Embedding c')

/-- Restriction along a surjective embedding preserves and reflects quasi-isomorphisms
in each degree. -/
lemma quasiIsoAt_restrictionMap_iff_of_surjective [e.IsRelIff]
    (he : Function.Surjective e.f) (j : ι)
    [K.HasHomology (e.f j)] [L.HasHomology (e.f j)]
    [(K.restriction e).HasHomology j] [(L.restriction e).HasHomology j] :
    QuasiIsoAt (restrictionMap φ e) j ↔ QuasiIsoAt φ (e.f j) := by
  rw [quasiIsoAt_iff' _ _ _ _ rfl rfl,
    quasiIsoAt_iff' φ _ _ _ (e.prev_f_of_surjective he rfl)
      (e.next_f_of_surjective he rfl)]
  apply ShortComplex.quasiIso_iff_of_arrow_mk_iso
  exact Iso.refl _

/-- Restriction along a surjective embedding of complex shapes preserves and reflects
quasi-isomorphisms. -/
lemma quasiIso_restrictionMap_iff_of_surjective [e.IsRelIff]
    (he : Function.Surjective e.f)
    [∀ j, K.HasHomology j] [∀ j, L.HasHomology j]
    [∀ j, (K.restriction e).HasHomology j] [∀ j, (L.restriction e).HasHomology j] :
    QuasiIso (restrictionMap φ e) ↔ QuasiIso φ := by
  rw [quasiIso_iff, quasiIso_iff]
  constructor
  · intro h j'
    obtain ⟨j, rfl⟩ := he j'
    exact (quasiIsoAt_restrictionMap_iff_of_surjective φ e he j).1 (h j)
  · intro h j
    exact (quasiIsoAt_restrictionMap_iff_of_surjective φ e he j).2 (h (e.f j))

end HomologicalComplex
