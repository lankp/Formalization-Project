/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/DegreeNegation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift

/-!
# Restriction of sections moved between equal degrees

## Main results

* `SheafOfModules.restriction_gradedCast_add_zsmul`: restriction commutes with
  `SheafOfModules.gradedCast` on a sum with an integer coefficient.
-/

@[expose] public section

open CategoryTheory Opposite

universe t a v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-! ### The calculus of degree transports -/

/-- Restriction of a section `x + c • y`, whose summands come from degrees equal to `k`, is the sum
of the restrictions. -/
theorem restriction_gradedCast_add_zsmul (K : ℤ → SheafOfModules.{a} R) {i j k : ℤ}
    (hi : i = k) (hj : j = k) {U V : Cᵒᵖ} (f : U ⟶ V) (c : ℤ) (x : (K i).val.obj U)
    (y : (K j).val.obj U) :
    (K k).val.map f (gradedCast (fun t ↦ (K t).val.obj U) hi x +
        c • gradedCast (fun t ↦ (K t).val.obj U) hj y) =
      gradedCast (fun t ↦ (K t).val.obj V) hi ((K i).val.map f x) +
        c • gradedCast (fun t ↦ (K t).val.obj V) hj ((K j).val.map f y) := by
  subst hi hj
  exact (map_add ((K _).val.map f).hom x (c • y)).trans
    (congrArg _ (map_zsmul ((K _).val.map f).hom c y))

end SheafOfModules

end
