/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/Groupoid/HomInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Preliminaries.Categories.GroupoidInFunctors.Basic

/-!
# Morphisms of groupoids in functors respect inverses

## References

* [Stacks Project, Tag 06K3](https://stacks.math.columbia.edu/tag/06K3)
* [Stacks Project, Tag 06K5](https://stacks.math.columbia.edu/tag/06K5)
-/

public section

open CategoryTheory

universe u v w

namespace Deformation.GroupoidInFunctors

/-- A morphism of groupoids in functors respects the inverses of arrows. -/
theorem Hom.mapArrows_inverseArrow {C : Type u} [Category.{v} C]
    {G H : GroupoidInFunctors.{u, v, w} C} (F : Hom G H) (T : C) (a : G.arrows.obj T) :
    F.mapArrows.app T (inverseArrow G T a) = inverseArrow H T (F.mapArrows.app T a) := by
  let b := (G.evaluationArrowEquiv T _ _).symm ⟨a, rfl, rfl⟩
  have hb : (H.evaluationArrowEquiv T _ _).symm
      ⟨F.mapArrows.app T a, F.map_source T a, F.map_target T a⟩ = (F.evaluation T).map b := by
    apply (H.evaluationArrowEquiv T _ _).injective
    apply Subtype.ext
    simpa only [F.evaluation_obj, b, Equiv.apply_symm_apply] using
      (F.evaluation_map_arrow T b).symm
  rw [inverseArrow_eq_of_endpoints H T _ (F.map_source T a) (F.map_target T a), hb]
  refine (F.evaluation_map_arrow T (Groupoid.inv b)).symm.trans ?_
  simp only [Groupoid.inv_eq_inv, Functor.map_inv, F.evaluation_obj]

end Deformation.GroupoidInFunctors
