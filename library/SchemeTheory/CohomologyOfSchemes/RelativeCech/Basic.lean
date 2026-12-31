/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeCech/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Direct and inverse images along a composite

## Main results

* `pushforward_comp_functor_map`: the direct image of a homomorphism along a composite.
* `unit_comp_app`: the unit `N ⟶ (u ≫ v)_* (u ≫ v)^* N` and the units for `u` and `v`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XL
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.RelativeCech

variable {W X Y Z : Scheme.{u}}

/-! ### Direct images along a composite -/

/-- The direct image of a homomorphism along a composite is the composite of the direct images. -/
theorem pushforward_comp_functor_map (u : Y ⟶ Z) (b : Z ⟶ X) {M N : Y.Modules}
    (g : M ⟶ N) :
    (pushforward u ⋙ pushforward b).map g = (pushforward (u ≫ b)).map g := rfl

/-! ### Units of composites -/

/-- The unit of the composite of the adjunctions for `u` and `v` is the unit for `u ≫ v` followed by
the isomorphism `(u ≫ v)^* ≅ u^* v^*`. -/
theorem unit_comp_app (u : Y ⟶ Z) (v : Z ⟶ X) (N : X.Modules) :
    ((pullbackPushforwardAdjunction v).comp (pullbackPushforwardAdjunction u)).unit.app N
      = (pullbackPushforwardAdjunction (u ≫ v)).unit.app N ≫
        (pushforward (u ≫ v)).map ((pullbackComp u v).inv.app N) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction v).comp
    (pullbackPushforwardAdjunction u)) (pullbackPushforwardAdjunction (u ≫ v))
    (pullbackComp u v).inv N
  rw [conjugateEquiv_pullbackComp_inv] at h
  exact h

end DCAG.AlgebraicGeometry.RelativeCech
