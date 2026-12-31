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
# The exterior-power filtration of the Euler sequence, on stalks

Let `R` be a commutative ring, grade `R[T₀, …, Tₙ]` by total degree and write `X = ℙⁿ_R`. The
Euler sequence

`0 ⟶ Ω_{X/R} ⟶ 𝒪_X(-1)^{⊕ (n+1)} ⟶ 𝒪_X ⟶ 0`

exhibits `E = 𝒪_X(-1)^{⊕ (n+1)}` as a two-step filtered sheaf of modules, with `Ω_{X/R}` the
first step and the invertible sheaf `𝒪_X` the quotient. A filtration of a module by a submodule
with invertible quotient induces a two-step filtration of each exterior power: the first step of
`⋀^{p+1} E` is the image of `⋀^{p+1} Ω_{X/R}` and the quotient is `⋀^p Ω_{X/R} ⊗ 𝒪_X`, which is
`⋀^p Ω_{X/R}`. So the induced filtration of `⋀^{p+1} E` ought to be a short exact sequence

`0 ⟶ ⋀^{p+1} Ω_{X/R} ⟶ ⋀^{p+1} E ⟶ ⋀^p Ω_{X/R} ⟶ 0`

whose first arrow is `⋀^{p+1}` of the first arrow of the Euler sequence. This file proves that
this sequence is split exact at every stalk: a splitting of the stalk of the Euler sequence
identifies `E_x` with `Ω_x × 𝒪_x`, and for a module with a free rank-one summand
`⋀^{p+1}(M × S) ≃ ⋀^{p+1} M × ⋀^p M`.

## Main results

* `exteriorPower.prodRightEquiv_map_inl`: the splitting of `⋀^{p+1}(M × S)` carries the image of
  `⋀^{p+1} M` onto the first factor.

## Implementation notes

The degree is `((p + 1 : ℕ) : ℤ)`, since homogeneous pieces of a sheaf of graded algebras are
indexed by `ℤ`. Stalks of exterior powers are taken with the sheaf of rings in the
`CategoryTheory.Sheaf.toRingCat` spelling (`projWedgeGerm`, `eulerWedgeGerm`), so that their module
structure over `projStalkRing` is found by instance search. Exactness in the middle is stated as
two implications rather than an equality of submodules, the kernel and range being submodules
over different stalk rings.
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
