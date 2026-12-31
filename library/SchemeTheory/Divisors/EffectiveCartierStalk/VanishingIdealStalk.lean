/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierStalk/VanishingIdealStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# The stalk at a point of the ideal sheaf of its reduced closure

Let `X` be a scheme and `x` a point of `X`. The ideal of the reduced closed subscheme with support
the closure of `{x}` generates the maximal ideal of the local ring at `x`.

## Main results

* `DCAG.Divisors.ideal_vanishingIdeal_closure_singleton`: on an affine open neighbourhood `U` of `x`
  the ideal cut out by the reduced closure of `{x}` is the prime ideal of `Γ(X, U)` corresponding to
  `x`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Divisors

section VanishingIdealStalk

variable {X : Scheme.{u}}

/-- On an affine open neighbourhood `U` of `x` the ideal cut out by the reduced closure of `{x}`
is the prime ideal of `Γ(X, U)` corresponding to `x`. -/
theorem ideal_vanishingIdeal_closure_singleton (x : X) (U : X.affineOpens)
    (hU : IsAffineOpen (U.1 : X.Opens)) (hx : x ∈ U.1) :
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).ideal U =
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have hsingleton : hU.fromSpec ⁻¹' ({x} : Set X) = {hU.primeIdealOf ⟨x, hx⟩} := by
    ext z
    change hU.fromSpec z = x ↔ z = hU.primeIdealOf ⟨x, hx⟩
    have hfrom : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x :=
      hU.fromSpec_primeIdealOf ⟨x, hx⟩
    exact ⟨fun h ↦ hU.fromSpec.isOpenEmbedding.injective (h.trans hfrom.symm),
      fun h ↦ h ▸ hfrom⟩
  have hclosure : hU.fromSpec ⁻¹' (Closeds.closure ({x} : Set X) : Set X) =
      closure {hU.primeIdealOf ⟨x, hx⟩} :=
    (hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      hU.fromSpec.continuous ({x} : Set X)).trans (congrArg closure hsingleton)
  change PrimeSpectrum.vanishingIdeal
    (hU.fromSpec ⁻¹' (Closeds.closure ({x} : Set X) : Set X)) = _
  exact (congrArg PrimeSpectrum.vanishingIdeal hclosure).trans
    ((PrimeSpectrum.vanishingIdeal_closure _).trans (PrimeSpectrum.vanishingIdeal_singleton _))

end VanishingIdealStalk

end DCAG.Divisors

end
