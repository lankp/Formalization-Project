/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/CechAmitsur.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Restriction of sections of a presheaf of modules along composites

## Main results

* `PresheafOfModules.restrictₛₗ_restrictₛₗ_op`: restriction along a composite is the composite of
  the restrictions.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

universe u v r m

namespace PresheafOfModules

section Cech

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}} (P : PresheafOfModules.{m} R)

/-- Restriction along a composite is the composite of the restrictions. -/
lemma restrictₛₗ_restrictₛₗ_op {U W V : C} (a : V ⟶ W) (g : W ⟶ U) (x : P.obj (op U)) :
    P.restrictₛₗ a.op (P.restrictₛₗ g.op x) = P.restrictₛₗ (a ≫ g).op x := by
  simp only [restrictₛₗ_apply, op_comp]
  exact (P.map_comp_apply g.op a.op x).symm

end Cech

end PresheafOfModules
