/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleRestrictionExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Restriction to a covering family of slices is conservative

A morphism of sheaves of modules is an isomorphism if its restrictions to the slices at a family
that covers the final object are isomorphisms.

## Main results

* `DCAG.SheafOfModules.isIso_of_isIso_overFunctor_map`: the criterion.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂ u m

/-! ### Joint conservativity of the restrictions to the slices at a covering family -/

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}}

/-- Let the objects `V i` cover the final object of the site. A morphism of sheaves of modules whose
restriction to the slice at every `V i` is an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_overFunctor_map {ι : Type*} {V : ι → C}
    (hV : J.CoversTop V) {A B : _root_.SheafOfModules.{w} R} (f : A ⟶ B)
    (hf : ∀ i, IsIso ((_root_.SheafOfModules.overFunctor.{w} R (V i)).map f)) : IsIso f := by
  have h : IsIso ((_root_.SheafOfModules.toSheaf.{w} R).map f) := by
    refine Sheaf.isIso_of_coversTop hV fun i ↦ ?_
    have := hf i
    exact inferInstanceAs (IsIso ((_root_.SheafOfModules.toSheaf.{w} (R.over (V i))).map
      ((_root_.SheafOfModules.overFunctor.{w} R (V i)).map f)))
  exact isIso_of_reflects_iso f (_root_.SheafOfModules.toSheaf.{w} R)

end DCAG.SheafOfModules

end
