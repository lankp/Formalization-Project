/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningInjectiveCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveStalk

/-!
# The unit of a flat morphism through the weakly associated points

Let $g : X' → X$ be a flat morphism of schemes and let $F$ be a quasi-coherent
$\mathcal O_X$-module. If the image of $g$ contains the weakly associated points of $F$, then
$F → g_* g^* F$ is injective.

## Main results

* `AlgebraicGeometry.mono_pullbackPushforwardUnit_of_weaklyAssociatedPoints_subset_range`

## References

* [Stacks Project, Tag 05PD](https://stacks.math.columbia.edu/tag/05PD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `g : X' ⟶ X` be flat and let `F` be quasi-coherent. If the image of `g` contains the weakly
associated points of `F`, then `F ⟶ g_* g^* F` is a monomorphism. -/
theorem mono_pullbackPushforwardUnit_of_weaklyAssociatedPoints_subset_range
    {X' X : Scheme.{u}} (g : X' ⟶ X) [Flat g] (F : X.Modules) [F.IsQuasicoherent]
    (hWA : DCAG.Divisors.weaklyAssociatedPoints F ⊆ Set.range g.base) :
    Mono ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) := by
  let : ((𝟭 X.Modules).obj F).IsQuasicoherent := inferInstanceAs F.IsQuasicoherent
  apply mono_of_stalk_injective_on_weaklyAssociatedPoints_of_source_quasicoherent
  intro x hx
  obtain ⟨x', rfl⟩ := hWA hx
  exact stalk_pullbackPushforwardUnit_injective_of_flat g F x'

end AlgebraicGeometry

end
