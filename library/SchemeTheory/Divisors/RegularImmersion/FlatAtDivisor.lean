/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/FlatAtDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RegularImmersion.RelativeFlatness
public import SchemeTheory.Divisors.RegularFlatRingMap
public import SchemeTheory.Divisors.Picard.RelativeEffectiveCartier
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# The ideal of a closed immersion in the local rings

Let `f : X ⟶ Y` be a closed immersion of schemes with ideal sheaf `I ⊆ 𝒪_Y`, and `x ∈ X`. The stalk
of `I` at `f x` is the kernel of `𝒪_{Y, f x} ⟶ 𝒪_{X, x}`.

## Main results

* `AlgebraicGeometry.stalk_ker_eq_of_affine_target`: the stalk of the ideal sheaf of a closed
  immersion is the kernel of its stalk map

## References

* [Stacks Project, Tag 062U](https://stacks.math.columbia.edu/tag/062U)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The stalk of the ideal sheaf of a closed immersion is the kernel of its stalk map. -/
theorem stalk_ker_eq_of_affine_target
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (x : X)
    (U : Y.Opens) (hU : IsAffineOpen U) (hx : f x ∈ U) :
    IdealSheafData.stalk f.ker (f x) =
      RingHom.ker (f.stalkMap x).hom := by
  have hle : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U := le_rfl
  have hsurj : Function.Surjective (f.appLE U (f ⁻¹ᵁ U) hle).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact f.app_surjective U hU
  rw [IdealSheafData.stalk_eq_map_germ f.ker (f x) ⟨U, hU⟩ hx, Scheme.Hom.ker_apply,
    DCAG.Flatness.ker_stalkMap_eq_map_germ f hU (hU.preimage f) hle hx hx hsurj,
    Scheme.Hom.appLE_eq_app]

end AlgebraicGeometry

end
