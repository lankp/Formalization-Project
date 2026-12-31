/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/WedgeFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.SheavesOfModules.ProjEulerSequence.ExteriorPowerMono

/-!
# A splitting of an exterior power

For a module `M` over a commutative ring `S`, there is an isomorphism
`⋀^{p+1}(M × S) ≃ ⋀^{p+1} M × ⋀^p M`. The inclusion of `M` induces the inclusion of the first
factor.

## Main results

* `exteriorPower.prodRightEquiv_map_inl`: the splitting of `⋀^{p+1}(M × S)` carries the image of
  `⋀^{p+1} M` onto the first factor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TopologicalSpace Opposite
open AlgebraicGeometry

universe u

/-! ### The exterior power of a module with a free rank-one summand, on the first factor -/

namespace exteriorPower

variable {S : Type u} [CommRing S] {M : Type u} [AddCommGroup M] [Module S M]

/-- The splitting of `⋀^{p+1}(M × S)` carries the image of `⋀^{p+1} M` onto the first
factor. -/
theorem prodRightEquiv_map_inl (p : ℕ) (u : ⋀[S]^(p + 1) M) :
    prodRightEquiv S M p (map (p + 1) (LinearMap.inl S M S) u) = (u, 0) := by
  refine Prod.ext ?_ ?_
  · change map (p + 1) (LinearMap.fst S M S) (map (p + 1) (LinearMap.inl S M S) u) = u
    rw [← LinearMap.comp_apply, ← map_comp, LinearMap.fst_comp_inl, map_id, LinearMap.id_apply]
  · have h : contraction (LinearMap.snd S M S) p (map (p + 1) (LinearMap.inl S M S) u) = 0 := by
      rw [← LinearMap.comp_apply, contraction_comp_map _ _ (LinearMap.snd_comp_inl S M S) p,
        LinearMap.zero_apply]
    change map p (LinearMap.fst S M S)
      (contraction (LinearMap.snd S M S) p (map (p + 1) (LinearMap.inl S M S) u)) = 0
    rw [h, map_zero]

end exteriorPower

end
