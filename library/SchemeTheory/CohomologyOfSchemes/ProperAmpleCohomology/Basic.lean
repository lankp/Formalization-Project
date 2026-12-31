/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperAmpleCohomology/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleTwistAcyclicity.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Serre vanishing over a Noetherian ring

Let `X` be proper over a Noetherian ring, `ℒ` ample on `X` and `ℱ` coherent.  Then there is a `d₀`
with `Hᵖ(X, ℱ ⊗ ℒ^{⊗ d}) = 0` for all `d ≥ d₀` and `p > 0`.

## Main results

* `DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist`: this
  statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0B5T
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

namespace DCAG.AlgebraicGeometry.ProperAmpleCohomology

/-- Let `X` be proper over a Noetherian ring, `ℒ` ample on `X` and `ℱ` coherent.  Then there is a
`d₀` with `Hᵖ(X, ℱ ⊗ ℒ^{⊗ d}) = 0` for all `d ≥ d₀` and `p > 0`. -/
@[stacks 0B5T "clause (4), the eventual vanishing of the higher cohomology of the high twists \
  of a coherent module, with one exponent serving every positive degree"]
theorem exists_isZero_Hgroup_tensorPowTwist {X : Scheme.{u}} {R : Type u}
    [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (F L : X.Modules) [_root_.SheafOfModules.IsCoherent F] [IsInvertibleModule X L]
    (hL : IsAmple X L) :
    ∃ d₀ : ℕ, ∀ d p : ℕ, d₀ ≤ d → 0 < p →
      IsZero (Hgroup X.ringCatSheaf ⊤ p
        (DCAG.RelativeVeryAmple.tensorModules X F (tensorPowModule X L (d : ℤ)))) := by
  have : IsLocallyNoetherian (Spec (CommRingCat.of R)) :=
    AlgebraicGeometry.isLocallyNoetherian_Spec.mpr inferInstance
  exact DCAG.AlgebraicGeometry.AmpleTwistAcyclicity.exists_isZero_hgroup_twist f L hL F

end DCAG.AlgebraicGeometry.ProperAmpleCohomology
