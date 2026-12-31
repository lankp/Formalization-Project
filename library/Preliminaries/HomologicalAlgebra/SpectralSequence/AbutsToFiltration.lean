/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Tactic.Ring
public import Preliminaries.HomologicalAlgebra.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Mathlib.CategoryTheory.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.AbutsTo

/-!
# The filtration of an abutment with a bounded infinity page

A cohomological spectral sequence which abuts to a graded object $H$ and whose terms
$E_\infty^{p,q}$ of total degree $n$ vanish unless $lo \le p \le hi$ gives a filtration of $H^n$
which starts at $lo$, ends at $hi$, and has the terms $E_\infty^{p, n-p}$ as graded pieces.

The abutment is AxiomMath's `CategoryTheory.SpectralSequence.AbutsTo`
(`Preliminaries.HomologicalAlgebra.AbutsTo`), and the infinity page is that of
`Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity`.

## Main results

* `CategoryTheory.SpectralSequence.AbutsTo.exists_filtration_of_isZero_pageInfinity`: the
  filtration of an abutment with a bounded infinity page.

## Tags

spectral sequence, abutment, filtration
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace SpectralSequence

variable {r₀ : ℤ} {E : CohomologicalSpectralSequence C r₀}

/-- **The filtration of an abutment with a bounded infinity page.**  If a spectral sequence abuts
to `H` and the terms $E_\infty^{p,q}$ with $p + q = n$ vanish unless $lo \le p \le hi$, then
$H^n$ has a decreasing filtration $G$ with $G^{lo} = H^n$ and $G^{hi + 1} = 0$ whose successive
quotients $G^p / G^{p+1}$ are the terms $E_\infty^{p, n - p}$. -/
theorem AbutsTo.exists_filtration_of_isZero_pageInfinity {H : ℤ → C} (hE : AbutsTo E H)
    (n lo hi : ℤ)
    (hz : ∀ p q : ℤ, p + q = n → p < lo ∨ hi < p → IsZero (E.pageInfinity (p, q))) :
    ∃ (G : ℤ → Subobject (H n)) (hG : Antitone G), G lo = ⊤ ∧ G (hi + 1) = ⊥ ∧
      ∀ p q : ℤ, p + q = n → Nonempty (E.pageInfinity (p, q) ≅
        cokernel (Subobject.ofLE (G (p + 1)) (G p) (hG (by lia)))) := by
  obtain ⟨-, F, hF, hbounds, hgr⟩ := hE
  have hstep : ∀ p : ℤ, p < lo ∨ hi < p → F n (p + 1) = F n p := by
    intro p hp
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, p + q = n := ⟨n - p, by lia⟩
    obtain ⟨e⟩ := hgr p q
    exact Subobject.eq_of_isZero_cokernel_ofLE _ ((hz p q rfl hp).of_iso e.symm)
  have hle : ∀ p : ℤ, p ≤ lo → F n p = F n lo := by
    intro p hp
    induction p, hp using Int.leInductionDown with
    | base => rfl
    | pred m hm ih => rw [← ih, ← hstep (m - 1) (by lia), sub_add_cancel]
  have hge : ∀ p : ℤ, hi + 1 ≤ p → F n p = F n (hi + 1) := by
    intro p hp
    induction p, hp using Int.leInduction with
    | base => rfl
    | succ m hm ih => rw [hstep m (by lia), ih]
  obtain ⟨a, b, -, ha, hb⟩ := hbounds n
  refine ⟨F n, hF n,
    top_le_iff.1 (ha ▸ hle (min a lo) (min_le_right a lo) ▸ hF n (min_le_left a lo)),
    le_bot_iff.1 (hb ▸ hge (max b (hi + 1)) (le_max_right b _) ▸ hF n (le_max_left b _)),
    fun p q hpq ↦ ?_⟩
  subst hpq
  exact hgr p q

end SpectralSequence

end CategoryTheory
