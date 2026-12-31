/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank89/IdealSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Regularity is invariant under isomorphism

## Main results

* `AlgebraicGeometry.isRegular_of_stalks`: a locally Noetherian scheme with regular local rings is
  regular.
* `AlgebraicGeometry.isRegular_of_iso`: regularity is invariant under isomorphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A locally Noetherian scheme whose local rings are regular is regular. -/
theorem isRegular_of_stalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) : IsRegular X := by
  have he : IsRegular X ↔ IsLocallyNoetherian X ∧
      ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := (isRegular_tfae X).out 1 2
  exact he.mpr ⟨inferInstance, h⟩

/-- A locally Noetherian scheme isomorphic to a regular scheme is regular. -/
theorem isRegular_of_iso {X Y : Scheme.{u}} [IsLocallyNoetherian X] (e : X ≅ Y)
    (hY : IsRegular Y) : IsRegular X := by
  refine isRegular_of_stalks fun x ↦ ?_
  have he : IsRegular Y ↔ IsLocallyNoetherian Y ∧
      ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) := (isRegular_tfae Y).out 1 2
  have := (he.mp hY).2 (e.hom x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv

end AlgebraicGeometry
