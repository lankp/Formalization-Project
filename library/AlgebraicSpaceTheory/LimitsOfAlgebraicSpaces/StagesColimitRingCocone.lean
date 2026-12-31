/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/StagesColimitRingCocone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Elementwise filtered colimits of commutative rings

`DCAG.IsStagesColimit` says elementwise that a type is the colimit of a directed system. For a
functor `R` from a nonempty directed preorder to commutative rings and a cocone `c` over it, `c` is
a colimit if its underlying types are one in this sense.

## Main results

* `DCAG.IsStagesColimit.nonempty_isColimit`: let `R` be a functor from a directed nonempty preorder
  to commutative rings and `c` a cocone on it. If `c.pt` is the filtered colimit of the `R i`
  elementwise (`IsStagesColimit`), then `c` is a colimit cocone.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 0BC7](https://stacks.math.columbia.edu/tag/0BC7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG

/-- Let `R` be a functor from a directed nonempty preorder to commutative rings and `c` a cocone on
it. If `c.pt` is the filtered colimit of the `R i` elementwise (`IsStagesColimit`), then `c` is a
colimit cocone. -/
theorem IsStagesColimit.nonempty_isColimit {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] (R : I ⥤ CommRingCat.{u}) (c : Cocone R)
    (h : IsStagesColimit (G := fun i ↦ R.obj i) (T := c.pt)
      (fun _ _ hij x ↦ R.map (homOfLE hij) x) (fun i x ↦ c.ι.app i x)) :
    Nonempty (IsColimit c) := by
  have : ReflectsColimitsOfShape I (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget CommRingCat.{u}) ?_⟩
  refine Types.FilteredColimit.isColimitOf' (R ⋙ forget CommRingCat.{u}) _ (fun x ↦ ?_)
    (fun i x y hxy ↦ ?_)
  · obtain ⟨i, s, hs⟩ := h.exists_stage x
    exact ⟨i, s, hs.symm⟩
  · obtain ⟨j, hij, hj⟩ := h.exists_trans_eq i x y hxy
    exact ⟨j, homOfLE hij, hj⟩

end DCAG
