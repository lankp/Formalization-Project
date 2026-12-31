/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/SmoothCurveLocalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; texts, proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Regular
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import SchemeTheory.PropertiesOfSchemes.Serre
import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# The local rings of a regular scheme

## Main results

* `AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk`: they are regular.
-/

public section

universe u

/-- The local rings of a regular scheme are regular. -/
theorem AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk {X : Scheme.{u}} (hX : IsRegular X)
    (x : X) : IsRegularLocalRing (X.presheaf.stalk x) :=
  (((isRegular_tfae X).out 1 2 rfl rfl).1 hX).2 x

end
