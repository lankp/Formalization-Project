/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/GermInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Preliminaries.CommutativeAlgebra.Localization.AwayToAtPrime
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective

/-!
# Injecting sections into a local ring

For an integral scheme, a locally Noetherian scheme, or a reduced scheme with only finitely many
irreducible components, every point has an affine open neighbourhood on which the canonical germ
map from sections to the local ring is injective.

## Main results

* `AlgebraicGeometry.exists_affineOpen_germ_injective_of_isReduced` treats reduced schemes with
  finitely many irreducible components.
-/

public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On a reduced scheme with finitely many irreducible components, every point admits an
affine open neighbourhood whose canonical map from its ring of sections to the local ring at
the point is injective. -/
@[stacks 0BX3 "part (3)"]
theorem exists_affineOpen_germ_injective_of_isReduced (X : Scheme.{u}) (x : X)
    [IsReduced X] (hX : (irreducibleComponents X).Finite) :
    ∃ (U : X.Opens) (hx : x ∈ U),
      IsAffineOpen U ∧ Function.Injective (X.presheaf.germ U x hx) := by
  have := X.isGermInjective_of_isReduced_of_finite_irreducibleComponents hX
  exact X.exists_germ_injective x

end AlgebraicGeometry

end
