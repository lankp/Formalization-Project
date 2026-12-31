/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/ClosedPointFinrank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The point of a residue field and global functions

For a point `x` of a scheme `X`, the composition `Spec κ(x) ⟶ X ⟶ Spec Γ(X, ⊤)` is given by the
evaluation of global functions at `x`.

## Main results

* `AlgebraicGeometry.Scheme.fromSpecResidueField_toSpecΓ`: this composition.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The canonical morphism `Spec κ(x) ⟶ X`, followed by `X ⟶ Spec Γ(X, ⊤)`, is given by the
evaluation of global functions at `x`. -/
theorem Scheme.fromSpecResidueField_toSpecΓ {X : Scheme.{u}} (x : X) :
    X.fromSpecResidueField x ≫ X.toSpecΓ = Spec.map (X.Γevaluation x) :=
  (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (X.residue x) ≫ ·) (X.fromSpecStalk_toSpecΓ x)).trans
      (Spec.map_comp _ _).symm)

end AlgebraicGeometry
