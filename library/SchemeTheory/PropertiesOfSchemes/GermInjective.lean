/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/GermInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective

/-!
# Affine opens whose sections embed in a local ring

## Main results

* `AlgebraicGeometry.exists_affineOpen_germ_injective_of_isReduced`: on a reduced scheme with
  finitely many irreducible components, every point has an affine open neighbourhood whose ring of
  sections embeds in the local ring at the point ([Stacks, Tag 0BX3]).
-/

public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On a reduced scheme with finitely many irreducible components, every point has an affine open
neighbourhood whose ring of sections embeds in the local ring at the point ([Stacks, Tag 0BX3 (3)]).
-/
@[stacks 0BX3 "part (3)"]
theorem exists_affineOpen_germ_injective_of_isReduced (X : Scheme.{u}) (x : X)
    [IsReduced X] (hX : (irreducibleComponents X).Finite) :
    ∃ (U : X.Opens) (hx : x ∈ U),
      IsAffineOpen U ∧ Function.Injective (X.presheaf.germ U x hx) := by
  have := X.isGermInjective_of_isReduced_of_finite_irreducibleComponents hX
  exact X.exists_germ_injective x

end AlgebraicGeometry

end
