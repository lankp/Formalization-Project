/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Homology.SpectralSequence.AbutsToFiltration
import StacksFrontier.Algebra.Homology.SpectralSequence.AbutsToVanishing

/-!
# Degeneration of a spectral sequence with one non-zero column or row

A cohomological spectral sequence whose page $E_r$ vanishes outside a set of positions such that
every differential on $E_r$ or a later page has its source or its target outside this set
degenerates at $E_r$.  If it abuts to $H$ and $E_r$ has one non-zero term $E_r^{p,q}$ of total
degree $n$, then $H^n \cong E_r^{p,q}$.

## Main results

* `CategoryTheory.SpectralSequence.degeneratesAt_of_isZero_page`: the degeneration.
* `CategoryTheory.SpectralSequence.AbutsTo.nonempty_iso_page`: the isomorphism of the abutment with
  the only non-zero term.

## References

* [Stacks, Tag 011O]

## Tags

spectral sequence, degeneration, edge morphism
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}
  {E : CohomologicalSpectralSequence C r₀}

/-- Let $S$ be a set of positions such that $E_r^{p,q} = 0$ for $(p, q) \notin S$ and such that for
$(p, q) \in S$ and $s \ge r$ the target $(p + s, q + 1 - s)$ of the differential of $E_s$ does not
lie in $S$.  Then every differential on the page $E_r$ or a later page has its source or its target
outside $S$, and the spectral sequence degenerates at $E_r$. -/
theorem degeneratesAt_of_isZero_page (S : Set (ℤ × ℤ)) {r : ℤ} (hr : r₀ ≤ r)
    (hS : ∀ pq : ℤ × ℤ, pq ∉ S → IsZero ((E.page r hr).X pq))
    (hd : ∀ pq ∈ S, ∀ s : ℤ, r ≤ s → pq + (s, 1 - s) ∉ S) : E.DegeneratesAt r hr := by
  intro s hs pq pq'
  by_cases h : (pq + (s, 1 - s) = pq')
  · subst h
    by_cases hp : pq ∈ S
    · exact (isZero_page_of_isZero_page E hr _ (hS _ (hd pq hp s hs)) s hs
        (hr.trans hs)).eq_of_tgt _ _
    · exact (isZero_page_of_isZero_page E hr _ (hS _ hp) s hs (hr.trans hs)).eq_of_src _ _
  · exact (E.page s (hr.trans hs)).shape _ _ h

/-- Let $E$ be a spectral sequence which degenerates at $E_r$ and abuts to $H$, and let $p + q = n$.
If $E_r^{p,q}$ is the only non-zero term of total degree $n$ on the page $E_r$, then
$H^n \cong E_r^{p,q}$: the filtration of $H^n$ has only the step $p$, whose graded piece is
$E_\infty^{p,q} \cong E_r^{p,q}$. -/
theorem AbutsTo.nonempty_iso_page {H : ℤ → C} (hE : AbutsTo E H) {r : ℤ} (hr : r₀ ≤ r)
    (h : E.DegeneratesAt r hr) (n p q : ℤ) (hpq : p + q = n)
    (hz : ∀ p' q' : ℤ, p' + q' = n → p' ≠ p → IsZero ((E.page r hr).X (p', q'))) :
    Nonempty (H n ≅ (E.page r hr).X (p, q)) := by
  have := hE.1
  obtain ⟨G, hG, htop, hbot, hgr⟩ := hE.exists_filtration_of_isZero_pageInfinity n p p
    fun p' q' h' hp ↦ isZero_pageInfinity_of_isZero_page E hr (p', q') (hz p' q' h' (by lia))
  obtain ⟨e⟩ := hgr p q hpq
  have h0 : Subobject.ofLE (G (p + 1)) (G p) (hG (by lia)) = 0 := by
    have : IsZero (G (p + 1) : C) := by
      rw [hbot]; exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
    exact this.eq_of_src _ _
  exact ⟨(asIso (⊤ : Subobject (H n)).arrow).symm ≪≫ Subobject.isoOfEq _ _ htop.symm ≪≫
    (cokernelIsoOfEq h0 ≪≫ cokernelZeroIsoTarget).symm ≪≫ e.symm ≪≫
    h.pageInfinityIso (p, q) r le_rfl⟩
end CategoryTheory.SpectralSequence
