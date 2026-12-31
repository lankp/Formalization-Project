/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RegularSpaceStalkBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Regularity along isomorphisms of local rings

## Main results

* `AlgebraicGeometry.isRegular_of_isIso_stalkMap`: a locally Noetherian scheme with a morphism to a
  regular scheme which is an isomorphism on every local ring is regular.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Regularity along isomorphisms of local rings. A locally Noetherian scheme `Y` with a morphism
`i : Y ⟶ X` to a regular scheme which induces an isomorphism on every local ring is regular: its
local rings are those of `X`. -/
theorem isRegular_of_isIso_stalkMap {X Y : Scheme.{u}} (i : Y ⟶ X)
    (hi : ∀ y : Y, IsIso (i.stalkMap y)) (hY : IsLocallyNoetherian Y) (hX : IsRegular X) :
    IsRegular Y := by
  have hiff (W : Scheme.{u}) : IsRegular W ↔ IsLocallyNoetherian W ∧
      ∀ x : W, IsRegularLocalRing (W.presheaf.stalk x) :=
    (isRegular_tfae W).out 1 2 (by simp) (by simp)
  obtain ⟨-, hregX⟩ := (hiff X).mp hX
  refine (hiff Y).mpr ⟨hY, fun y ↦ ?_⟩
  have := hi y
  have := hregX (i y)
  exact IsRegularLocalRing.of_ringEquiv (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv

end AlgebraicGeometry
