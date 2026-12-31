/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/AbutsToVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.ExtremalEpi
public import Preliminaries.HomologicalAlgebra.AbutsTo
import Preliminaries.HomologicalAlgebra.Boundedness

/-!
# Vanishing of the abutment of a spectral sequence

## Main results

* `CategoryTheory.SpectralSequence.isZero_pageInfinity_of_isZero_page`: a zero term of a page is
  zero on the infinity page.
* `CategoryTheory.SpectralSequence.AbutsTo.isZero_of_isZero_page`: if the terms `E_r^{p,q}` with
  `p + q = n` of a page are zero, then so is the abutment in degree `n`.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A zero term of the page `E_r` is zero on the infinity page. -/
theorem isZero_pageInfinity_of_isZero_page {r₀ : ℤ} (E : CohomologicalSpectralSequence C r₀)
    {r : ℤ} (hr : r₀ ≤ r) (pq : ℤ × ℤ) [E.HasPageInfinityAt pq]
    (hz : IsZero ((E.page r hr).X pq)) : IsZero (E.pageInfinity pq) := by
  have hsr : r ≤ max r (E.rMin pq) := le_max_left _ _
  have hs0 : r₀ ≤ max r (E.rMin pq) := hr.trans hsr
  have : E.HasEdgeMonoAtFrom pq (max r (E.rMin pq)) :=
    ⟨(E.rToMin_LE_rMin pq).trans (le_max_right _ _)⟩
  have : E.HasEdgeEpiAtFrom pq (max r (E.rMin pq)) :=
    ⟨(E.rFromMin_LE_rMin pq).trans (le_max_right _ _)⟩
  exact IsZero.of_iso (isZero_page_of_le E hr pq hz _ hsr hs0)
    (E.pageInfinityIso pq (max r (E.rMin pq)))

/-- If a spectral sequence abuts to `H` and the terms `E_∞^{p,q}` with `p + q = n` are zero, then
`H n` is zero. -/
theorem AbutsTo.isZero_of_isZero_pageInfinity {r₀ : ℤ} {E : CohomologicalSpectralSequence C r₀}
    {H : ℤ → C} (hE : AbutsTo E H) (n : ℤ)
    (hz : ∀ p q : ℤ, p + q = n → IsZero (E.pageInfinity (p, q))) : IsZero (H n) := by
  obtain ⟨hinf, F, hF, hbounds, hgr⟩ := hE
  have hIso : ∀ p : ℤ, E.pageInfinity (p, n - p) ≅
      cokernel (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia))) := by
    intro p
    have heq : p + (n - p) = n := by lia
    conv_rhs => rw [← heq]
    exact (hgr p (n - p)).some
  have hstep : ∀ p : ℤ, F n (p + 1) = F n p := by
    intro p
    have hzc : IsZero (cokernel (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia)))) :=
      IsZero.of_iso (hz p (n - p) (by lia)) (hIso p).symm
    have : Epi (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia))) :=
      Preadditive.epi_of_isZero_cokernel _ hzc
    have : IsIso (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia))) :=
      isIso_of_mono_of_epi _
    refine le_antisymm (hF n (by lia)) (Subobject.le_of_comm
      (inv (Subobject.ofLE (F n (p + 1)) (F n p) (hF n (by lia)))) ?_)
    rw [← Subobject.ofLE_arrow (hF n (show p ≤ p + 1 by lia)), IsIso.inv_hom_id_assoc]
  have hconst : ∀ a b : ℤ, a ≤ b → F n a = F n b := by
    intro a b hab
    induction b, hab using Int.leInduction with
    | base => rfl
    | succ m hm ih => rw [ih, hstep m]
  obtain ⟨a, b, hab, ha, hb⟩ := hbounds n
  have htb : (⊥ : Subobject (H n)) = ⊤ := by rw [← hb, ← ha, hconst a b hab]
  have : IsIso ((⊥ : Subobject (H n)).arrow) :=
    (Subobject.isIso_arrow_iff_eq_top (⊥ : Subobject (H n))).2 htb
  exact IsZero.of_epi_eq_zero (⊥ : Subobject (H n)).arrow Subobject.bot_arrow

/-- If a spectral sequence abuts to `H` and the terms `E_r^{p,q}` with `p + q = n` of a page are
zero, then `H n` is zero. -/
theorem AbutsTo.isZero_of_isZero_page {r₀ : ℤ} {E : CohomologicalSpectralSequence C r₀}
    {H : ℤ → C} (hE : AbutsTo E H) {r : ℤ} (hr : r₀ ≤ r) (n : ℤ)
    (hz : ∀ p q : ℤ, p + q = n → IsZero ((E.page r hr).X (p, q))) : IsZero (H n) := by
  refine hE.isZero_of_isZero_pageInfinity n fun p q hpq ↦ ?_
  have : E.HasPageInfinityAt (p, q) := hE.1 p q
  exact isZero_pageInfinity_of_isZero_page E hr (p, q) (hz p q hpq)

end CategoryTheory.SpectralSequence
