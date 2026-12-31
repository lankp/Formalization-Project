/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmoduleGlueOpens/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.GabberColimit.Basic

/-!
# Gluing submodules of a module

Let `F` be a module on a scheme, `W i` opens and `N i` submodules of `F`.

## Main definitions

* `DCAG.AlgebraicGeometry.SubmoduleGlueOpens.glue`: the submodule of `F` of sections over `U` whose
  restriction to each `U ⊓ W i` lies in `N i`

## Main results

* `DCAG.AlgebraicGeometry.SubmoduleGlueOpens.glue_obj_of_le`: if the `N i` agree on the opens in two
  of the `W i`, then over an open in `W j` the glued submodule is `N j`. The `W i` need not cover.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SubmoduleGlueOpens

open DCAG.AlgebraicGeometry.GabberColimit

variable {X : Scheme.{u}} {F : X.Modules} {ι : Type*}

/-- Restriction from `U` to `V` and then to `W`, with the second written as `F.val.map`. -/
theorem valRes_res {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (x : Γ(F, U)) :
    F.val.map (homOfLE h2).op (F.presheaf.map (homOfLE h1).op x) =
      F.presheaf.map (homOfLE (h2.trans h1)).op x :=
  res_res F h1 h2 x

/-- Restriction from `U` to `V` and then to `W`, with the first written as `F.val.map`. -/
theorem res_valRes {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (x : Γ(F, U)) :
    F.presheaf.map (homOfLE h2).op (F.val.map (homOfLE h1).op x) =
      F.presheaf.map (homOfLE (h2.trans h1)).op x :=
  res_res F h1 h2 x

section Glue

variable (W : ι → X.Opens) (N : ι → F.Submodule)

/-- The restriction of a section over `U` to `U ⊓ W i` lies in `N i` for every `i`. -/
def IsGlued {U : X.Opens} (s : Γ(F, U)) : Prop :=
  ∀ i, F.presheaf.map (homOfLE (inf_le_left : U ⊓ W i ≤ U)).op s ∈ (N i).obj (op (U ⊓ W i))

/-- The submodule of sections over `U` whose restriction to `U ⊓ W i` lies in `N i` for every
`i`. -/
def localGlue (U : X.Opens) : Submodule Γ(X, U) Γ(F, U) where
  carrier := {s | IsGlued W N s}
  add_mem' := by
    intro a b ha hb i
    rw [map_add]
    exact Submodule.add_mem _ (ha i) (hb i)
  zero_mem' := by
    intro i
    rw [map_zero]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c s hs i
    rw [F.map_smul (homOfLE (inf_le_left : U ⊓ W i ≤ U)) c s]
    exact Submodule.smul_mem _ _ (hs i)

/-- The submodules `localGlue W N U` as a submodule of the presheaf of modules. -/
def preGlue : F.val.Submodule where
  obj U := localGlue W N U.unop
  map {U V} f := by
    rintro s hs i
    have key := (N i).map_mem
      (homOfLE (inf_le_inf_right (W i) f.unop.le : V.unop ⊓ W i ≤ U.unop ⊓ W i)).op (hs i)
    rwa [valRes_res (inf_le_left : U.unop ⊓ W i ≤ U.unop)
        (inf_le_inf_right (W i) f.unop.le : V.unop ⊓ W i ≤ U.unop ⊓ W i) s,
      ← res_res F f.unop.le (inf_le_left : V.unop ⊓ W i ≤ V.unop) s] at key

/-- The submodule of `F` of sections over `U` whose restriction to `U ⊓ W i` lies in `N i` for every
`i`. -/
def glue : F.Submodule where
  toSubmodule := preGlue W N
  isSheaf := by
    intro U s hs i
    refine (N i).isSheaf _ fun x hx ↦ ?_
    obtain ⟨V, f, hf, hxV⟩ := hs x hx.1
    refine ⟨V ⊓ W i, homOfLE (inf_le_inf_right (W i) f.le), ?_, hxV, hx.2⟩
    have key : F.presheaf.map (homOfLE (inf_le_left : V ⊓ W i ≤ V)).op
        (F.presheaf.map (homOfLE f.le).op s) ∈ (N i).obj (op (V ⊓ W i)) := hf i
    rwa [res_res F f.le (inf_le_left : V ⊓ W i ≤ V) s,
      ← res_res F (inf_le_left : U.unop ⊓ W i ≤ U.unop)
        (inf_le_inf_right (W i) f.le : V ⊓ W i ≤ U.unop ⊓ W i) s] at key

/-- The submodules `N i` and `N j` agree over every open in `W i` and `W j`, for all `i` and `j`. -/
def Agree : Prop :=
  ∀ (i j : ι) (V : X.Opens), V ≤ W i → V ≤ W j → (N i).obj (op V) = (N j).obj (op V)

/-- If the `N i` agree, then over an open in `W j` the glued submodule is `N j`. -/
theorem glue_obj_of_le (hagree : Agree W N) {U : X.Opens} {j : ι} (hUW : U ≤ W j) :
    (glue W N).obj (op U) = (N j).obj (op U) := by
  refine SetLike.ext fun s ↦ ?_
  obtain ⟨s, rfl⟩ : ∃ y : Γ(F, U), y = s := ⟨s, rfl⟩
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have key := (N j).map_mem
      (homOfLE (le_inf le_rfl hUW : U ≤ U ⊓ W j)).op (h j)
    rwa [valRes_res (inf_le_left : U ⊓ W j ≤ U) (le_inf le_rfl hUW : U ≤ U ⊓ W j) s,
      res_self] at key
  · rw [hagree i j (U ⊓ W i) inf_le_right (inf_le_left.trans hUW)]
    exact (N j).map_mem (homOfLE (inf_le_left : U ⊓ W i ≤ U)).op h

end Glue

/-- The sections of a submodule of `F` over `U`, as a submodule of `Γ(F, U)` over `Γ(X, U)`;
`N.obj (op U)` has another ring in its type, for which instances are not found. -/
def sections (N : F.Submodule) (U : X.Opens) : Submodule Γ(X, U) Γ(F, U) :=
  N.obj (op U)

end DCAG.AlgebraicGeometry.SubmoduleGlueOpens
