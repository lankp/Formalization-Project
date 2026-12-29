/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ResidueFieldEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Evaluating sections in the residue field at a point

Evaluation of a section at a point of a scheme is the composite of the germ map with the
quotient map of the local ring at that point. This file shows that it is computed by pulling
back along the canonical morphism from the spectrum of the residue field, that it commutes with
the restriction maps of morphisms of schemes, and that finitely many elements of the residue
field are simultaneously values of sections over a single open neighbourhood of the point.

## Main results

* `AlgebraicGeometry.fromSpecResidueField_appTop`: pulling a global section back along
  `Spec κ(x) ⟶ X` computes evaluation at `x`.

## References

* [Stacks Project, Tag 01J1](https://stacks.math.columbia.edu/tag/01J1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- Pulling a global section back along the canonical morphism `Spec κ(x) ⟶ X` and identifying
the global sections of `Spec κ(x)` with `κ(x)` is evaluation at `x`. -/
theorem fromSpecResidueField_appTop (x : X) :
    (X.fromSpecResidueField x).appTop ≫ (Scheme.ΓSpecIso (X.residueField x)).hom =
      X.Γevaluation x := by
  rw [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, Scheme.fromSpecStalk_appTop]
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact X.germ_residue (U := ⊤) x trivial

end AlgebraicGeometry

end
