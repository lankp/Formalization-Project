/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks
public import Preliminaries.Tags.StacksAttribute

/-!
# The pushforward of sheaves along a closed embedding

Let `i : Z ⟶ X` be a continuous map.

## Main definitions

* `ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange`: for a closed embedding `i`,
  the stalk of `i_* F` at a point outside the image is a terminal object.
* `ClosedImmersionSheaves.sheafPushforwardFullyFaithful`: `i_*` is fully faithful if `Z` has the
  topology induced by `i`.
* `DCAG.subsetInclusion`: the inclusion of a subset of `X`.

## References

* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open TopCat
open scoped AlgebraicGeometry

universe v u

namespace ClosedImmersionSheaves

open TopCat.Presheaf

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

variable {C : Type u} [Category.{v} C] {X Z : TopCat.{v}}

section Stalks

variable [HasColimits.{v} C] (i : Z ⟶ X) {F : Z.Presheaf C} (hF : F.IsSheaf)

omit [HasColimits.{v} C] in
/-- If `i⁻¹(V)` is empty, then `(i_* F)(V)` is a terminal object. -/
noncomputable def isTerminalPushforwardObj (V : Opens X) (hV : (Opens.map i).obj V = ⊥) :
    IsTerminal ((i _* F).obj (op V)) :=
  TopCat.Sheaf.isTerminalOfEqEmpty (⟨F, hF⟩ : Z.Sheaf C) hV

/-- If `x ∈ W` and `i⁻¹(W)` is empty, then `(i_* F)(W) ⟶ (i_* F)_x` is an isomorphism. -/
noncomputable def pushforwardStalkIsoOfEmptyPreimage
    (x : X) (W : Opens X) (hxW : x ∈ W) (hW : (Opens.map i).obj W = ⊥) :
    (i _* F).obj (op W) ≅ stalk (i _* F) x := by
  have hT : ∀ V : Opens X, V ≤ W → IsTerminal ((i _* F).obj (op V)) := by
    intro V hVW
    refine isTerminalPushforwardObj i hF V (le_antisymm ?_ bot_le)
    intro z hz
    have h2 : z ∈ (Opens.map i).obj W := hVW hz
    rw [hW] at h2
    exact h2
  have hTW : IsTerminal ((i _* F).obj (op W)) := hT W le_rfl
  let c : Cocone ((OpenNhds.inclusion x).op ⋙ (i _* F)) :=
    { pt := (i _* F).obj (op W)
      ι := { app := fun _ ↦ hTW.from _
             naturality := fun _ _ _ ↦ hTW.hom_ext _ _ } }
  refine ⟨germ (i _* F) W x hxW, colimit.desc _ c, hTW.hom_ext _ _, ?_⟩
  refine stalk_hom_ext _ fun V hxV ↦ ?_
  have hxV' : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  have hTV' : IsTerminal ((i _* F).obj (op (V ⊓ W))) := hT (V ⊓ W) inf_le_right
  have e1 : (i _* F).map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op ≫
      germ (i _* F) (V ⊓ W) x hxV' = germ (i _* F) V x hxV :=
    germ_res (i _* F) (homOfLE inf_le_left) x hxV'
  have e2 : (i _* F).map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op ≫
      germ (i _* F) (V ⊓ W) x hxV' = germ (i _* F) W x hxW :=
    germ_res (i _* F) (homOfLE inf_le_right) x hxV'
  have key : hTW.from ((i _* F).obj (op V)) ≫
      (i _* F).map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op
      = (i _* F).map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op := hTV'.hom_ext _ _
  have hdesc : germ (i _* F) V x hxV ≫ colimit.desc _ c
      = hTW.from ((i _* F).obj (op V)) := colimit.ι_desc c (op ⟨V, hxV⟩)
  rw [Category.comp_id, ← Category.assoc, hdesc, ← e2, ← Category.assoc, key, e1]

/-- Let `i : Z ⟶ X` be a closed embedding and `F` a sheaf on `Z`. For `x` outside the image of `i`
the stalk `(i_* F)_x` is a terminal object. -/
@[stacks 00AE, ega "0 4.2.5" "zero stalks outside X"]
noncomputable def isTerminalStalkPushforwardOfNotMemRange
    (hi : IsClosedEmbedding (ConcreteCategory.hom i)) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i)) :
    IsTerminal (stalk (i _* F) x) := by
  let W : Opens X := ⟨(Set.range (ConcreteCategory.hom i))ᶜ, hi.isClosed_range.isOpen_compl⟩
  have hW : (Opens.map i).obj W = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    exact absurd (Set.mem_range_self z) hz
  exact IsTerminal.ofIso (isTerminalPushforwardObj i hF W hW)
    (pushforwardStalkIsoOfEmptyPreimage i hF x W hx hW)

end Stalks

section FullyFaithful

variable {i : Z ⟶ X}

/-- The pushforward of presheaves along `i` is fully faithful if `Z` has the topology induced by
`i`. -/
noncomputable def presheafPushforwardFullyFaithful
    (hi : IsInducing (ConcreteCategory.hom i)) :
    (Presheaf.pushforward C i).FullyFaithful := by
  have hcounitApp : ∀ V : Opens Z, IsIso (hi.adjunction.counit.app V) := fun V ↦
    ⟨⟨eqToHom (hi.map_functorObj V).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hcounit : IsIso hi.adjunction.counit := NatIso.isIso_of_isIso_app _
  have ff : hi.functor.FullyFaithful := Adjunction.fullyFaithfulROfIsIsoCounit hi.adjunction
  have : hi.functor.Full := ff.full
  have : hi.functor.Faithful := ff.faithful
  have adjOp : hi.functor.op ⊣ (Opens.map i).op := hi.adjunction.op
  have hunitOp : IsIso adjOp.unit := inferInstance
  have hwunit : IsIso (Adjunction.whiskerLeft C adjOp).unit := by
    have h1 : ∀ P, IsIso ((Adjunction.whiskerLeft C adjOp).unit.app P) := by
      intro P
      have h2 : ∀ z, IsIso (((Adjunction.whiskerLeft C adjOp).unit.app P).app z) := by
        intro z
        rw [Adjunction.whiskerLeft_unit_app_app]
        exact Functor.map_isIso P (adjOp.unit.app z)
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  exact @Adjunction.fullyFaithfulLOfIsIsoUnit _ _ _ _ _ _ (Adjunction.whiskerLeft C adjOp) hwunit

/-- The pushforward of sheaves along `i` is fully faithful if `Z` has the topology induced by `i`.
-/
noncomputable def sheafPushforwardFullyFaithful
    (hi : IsInducing (ConcreteCategory.hom i)) :
    (Sheaf.pushforward C i).FullyFaithful := by
  have ffp := presheafPushforwardFullyFaithful (C := C) hi
  have hcomp : (Sheaf.pushforward C i ⋙ sheafToPresheaf _ _).FullyFaithful :=
    (CategoryTheory.fullyFaithfulSheafToPresheaf _ _).comp ffp
  have hF : (sheafToPresheaf (Opens.grothendieckTopology (X : TopCat)) C).Faithful :=
    inferInstance
  exact @Functor.FullyFaithful.ofCompFaithful _ _ _ _ _ _ _ _ hF hcomp

end FullyFaithful

add_to_stacks 00AE "`(i_* F)_{i(z)} ⟶ F_z` is an isomorphism"
  TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
add_to_ega "0 3.4.5" "more general"
  TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing

end ClosedImmersionSheaves

namespace DCAG

/-- The inclusion of a subset of `X`, as a morphism of topological spaces. -/
def subsetInclusion (X : TopCat.{u}) (Z : Set X) : TopCat.of Z ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

end DCAG
