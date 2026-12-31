/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/StalkOfSize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.Topology.Category.TopCat.OpenNhds
public import Mathlib.Topology.Sheaves.Presheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stalks of presheaves with values in a larger universe

The stalk of a presheaf with values in `Type (max u t)` on a space in `TopCat.{u}`. For
`TopCat.Presheaf.stalk` the universe of the values is that of the space.

## Main definitions

* `TopCat.Presheaf.stalkOfSize`: the stalk at a point.
* `TopCat.Presheaf.germOfSize`: the germ of a section at a point.

## Main results

* `TopCat.Presheaf.germOfSize_res_apply`: a section and its restriction have the same germ.
* `TopCat.Presheaf.germOfSize_eq`: sections with the same germ agree on a neighbourhood.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u t

noncomputable section

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

/-- The stalk at `x` of a presheaf with values in `Type (max u t)`: the colimit of the sections
over the open neighbourhoods of `x`. -/
def stalkOfSize (𝒢 : X.Presheaf (Type (max u t))) (x : X) : Type (max u t) :=
  colimit ((OpenNhds.inclusion x).op ⋙ 𝒢)

/-- The germ at `x` of the sections over an open neighbourhood `V` of `x`. -/
@[ega "0 3.1.6" "special case"]
def germOfSize (𝒢 : X.Presheaf (Type (max u t))) (V : Opens X) (x : X) (hx : x ∈ V) :
    𝒢.obj (op V) ⟶ stalkOfSize.{u, t} 𝒢 x :=
  colimit.ι ((OpenNhds.inclusion x).op ⋙ 𝒢) (op ⟨V, hx⟩)

/-- A section and its restriction to a smaller open neighbourhood of `x` have the same germ at
`x`. -/
lemma germOfSize_res_apply (𝒢 : X.Presheaf (Type (max u t))) {V W : Opens X} (i : V ⟶ W) (x : X)
    (hx : x ∈ V) (s : 𝒢.obj (op W)) :
    germOfSize.{u, t} 𝒢 V x hx (𝒢.map i.op s) = germOfSize.{u, t} 𝒢 W x (i.le hx) s :=
  congrFun (congrArg (fun f ↦ (ConcreteCategory.hom f : _ → _))
    (colimit.w ((OpenNhds.inclusion x).op ⋙ 𝒢)
      (op (show (⟨V, hx⟩ : OpenNhds x) ⟶ ⟨W, i.le hx⟩ from i)))) s

/-- Two sections with the same germ at `x` agree on an open neighbourhood of `x`. -/
lemma germOfSize_eq (𝒢 : X.Presheaf (Type (max u t))) {V W : Opens X} (x : X) (hV : x ∈ V)
    (hW : x ∈ W) (s : 𝒢.obj (op V)) (s' : 𝒢.obj (op W))
    (h : germOfSize.{u, t} 𝒢 V x hV s = germOfSize.{u, t} 𝒢 W x hW s') :
    ∃ (U : Opens X) (_ : x ∈ U) (iV : U ⟶ V) (iW : U ⟶ W), 𝒢.map iV.op s = 𝒢.map iW.op s' := by
  obtain ⟨U, iV, iW, e⟩ := (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ 𝒢)).eq_iff.mp h
  exact ⟨(unop U).1, (unop U).2, iV.unop, iW.unop, e⟩

end TopCat.Presheaf

end
