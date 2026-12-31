/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/AbelianPushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Stalks
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalks of the pushforward of an abelian sheaf

## Main results

* `TopCat.Presheaf.stalkPushforward_naturality`: for a map `i : Z ⟶ X` and `z ∈ Z`, the morphisms
  `(i_* F)_{i(z)} ⟶ F_z` are natural in the presheaf `F`.

## References

* [Stacks Project, Tag 01AX](https://stacks.math.columbia.edu/tag/01AX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

universe u

namespace TopCat.Presheaf

/-- For a map `i : Z ⟶ X` and `z ∈ Z`, the morphisms `(i_* F)_{i(z)} ⟶ F_z` are natural in the
presheaf `F` of abelian groups. -/
@[ega "0 3.4.4" "special case"]
lemma stalkPushforward_naturality
    {Z X : TopCat.{u}} (i : Z ⟶ X) {F G : Z.Presheaf AddCommGrpCat.{u}} (φ : F ⟶ G) (z : Z) :
    F.stalkPushforward AddCommGrpCat i z ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat z).map φ =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat (i.hom z)).map
        ((TopCat.Presheaf.pushforward AddCommGrpCat i).map φ) ≫
          G.stalkPushforward AddCommGrpCat i z := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  rw [TopCat.Presheaf.stalkPushforward_germ_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map i).obj U) z hU φ,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc U (i.hom z) hU, TopCat.Presheaf.pushforward_map_app,
    TopCat.Presheaf.stalkPushforward_germ]

end TopCat.Presheaf
