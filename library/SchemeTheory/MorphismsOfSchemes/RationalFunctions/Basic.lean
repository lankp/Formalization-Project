/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RationalFunctions/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute

/-!
# Global functions on nested open subschemes

## Main results

* `AlgebraicGeometry.homOfLE_appTop_topIso_inv`: for opens `U ≤ V` the map on global functions of `U
  ⟶ V` is the restriction.

## References

* [Stacks Project, Tag 01RT](https://stacks.math.columbia.edu/tag/01RT)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Two composites of restrictions with the same source and target agree. -/
private lemma presheaf_map_square {A B B' A' : (Opens X)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ B') (f' : A ⟶ A') (g' : A' ⟶ B') :
    X.presheaf.map f ≫ X.presheaf.map g = X.presheaf.map f' ≫ X.presheaf.map g' := by
  rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
  congr 1

/-- For opens `U ≤ V` the map on global functions of the inclusion `U ⟶ V` is the restriction from
`V` to `U`. -/
lemma homOfLE_appTop_topIso_inv {U V : X.Opens} (h : U ≤ V) (f : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv f) =
      U.topIso.inv ((X.presheaf.map (homOfLE h).op) f) := by
  refine ConcreteCategory.congr_hom (?_ :
    V.topIso.inv ≫ (X.homOfLE h).appTop = X.presheaf.map (homOfLE h).op ≫ U.topIso.inv) f
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  exact presheaf_map_square _ _ _ _

end AlgebraicGeometry
