/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Ext
import Mathlib.RingTheory.Regular.Flat
import Preliminaries.CommutativeAlgebra.Depth.Dimension

/-!
# Cohen-Macaulay local rings and the vanishing of Ext

## Main results

* `ModuleCat.exists_isRegular_of_le_depth`: a regular sequence of the length of the depth.
* `Module.IsMaximalCohenMacaulay.of_le_depth_quotient`: the local ring at `p` is Cohen-Macaulay if
  the depth of the ring with respect to `R / p` is at least the dimension of the local ring.

## Tags

Cohen-Macaulay ring, depth, Ext
-/

public section

open Module CategoryTheory

universe u

namespace Module.IsMaximalCohenMacaulay

/-- A regular sequence in a prime ideal `p` from the depth of the ring with respect to a module with
support $V(p)$. -/
theorem _root_.ModuleCat.exists_isRegular_of_le_depth {R : Type u} [CommRing R]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] {N : Type u} [AddCommGroup N] [Module R N]
    [Module.Finite R N]
    (hN : Module.support R N = PrimeSpectrum.zeroLocus p) {d : ℕ}
    (hd : d ≤ (ModuleCat.of R N).depth (.of R R)) :
    ∃ rs : List R, rs.length = d ∧ (∀ r ∈ rs, r ∈ p) ∧ RingTheory.Sequence.IsRegular R rs := by
  have hlt : p • (⊤ : Submodule R R) < ⊤ := by
    simpa [lt_top_iff_ne_top] using Ideal.IsPrime.ne_top ‹_›
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext p d (.of R R) hlt (.of R N) hN
    ((ModuleCat.le_depth_iff _).1 hd)

/-- Let `p` be a prime ideal of a Noetherian ring `R`.  If $\mathrm{Ext}^i(R/p, R) = 0$ for all `i`
less than a bound `d` of the dimension of the local ring at `p`, then this local ring is
Cohen-Macaulay. -/
theorem of_le_depth_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R)
    [p.IsPrime] {d : ℕ} (hd : d ≤ (ModuleCat.of R (R ⧸ p)).depth (.of R R))
    (hdim : ringKrullDim (Localization.AtPrime p) ≤ d) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  refine le_antisymm (Module.depth_le_ringKrullDim _) (hdim.trans ?_)
  obtain ⟨rs, hrs, hmem, hreg⟩ := ModuleCat.exists_isRegular_of_le_depth p
    (by rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]) hd
  have h1 := hreg.1.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p hmem
  have h2 := Module.le_depth_of_isRegular (IsLocalRing.maximalIdeal (Localization.AtPrime p))
    (fun r hr ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p s).2 (hmem s hs)) h1
  rw [List.length_map, hrs] at h2
  exact_mod_cast h2

end Module.IsMaximalCohenMacaulay
