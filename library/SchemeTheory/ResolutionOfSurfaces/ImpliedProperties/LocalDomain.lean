/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ImpliedProperties/LocalDomain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Regular

/-!
# Regular schemes and isomorphisms

## Main results

* `AlgebraicGeometry.IsRegular.of_iso`: a scheme isomorphic to a regular scheme is regular.

## References

* [Stacks Project, Tag 0BGI](https://stacks.math.columbia.edu/tag/0BGI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct nonZeroDivisors

universe u

namespace AlgebraicGeometry

/-- A scheme isomorphic to a regular scheme is regular. -/
theorem IsRegular.of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hY : IsRegular Y) :
    IsRegular X := by
  intro x
  obtain ⟨U, hxU, hreg⟩ := hY (e.hom.base x)
  have hrange : U.1 ≤ e.hom.opensRange := fun y _ ↦ ⟨e.inv.base y, by simp⟩
  have : IsIso (e.hom.app U.1) := e.hom.isIso_app U.1 hrange
  exact ⟨⟨e.hom ⁻¹ᵁ U.1, U.2.preimage_of_isIso e.hom⟩, hxU,
    IsRegularRing.of_ringEquiv (asIso (e.hom.app U.1)).commRingCatIsoToRingEquiv⟩

end AlgebraicGeometry
