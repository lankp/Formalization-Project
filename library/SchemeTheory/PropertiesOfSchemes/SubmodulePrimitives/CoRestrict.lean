/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmodulePrimitives/CoRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.SubmoduleGlueOpens.Basic
public import SchemeTheory.PropertiesOfSchemes.SubmoduleRestrict.Basic

/-!
# The largest submodule with a given restriction to an open

Let `f : Y ⟶ X` be an open immersion, `F` a module on `X` and `P` a submodule of `F.restrict f`.

## Main definitions

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.coRestrict`: the submodule of `F` whose sections over
  `U` are those that restrict into `P` over every open of `Y` with image inside `U`.

## Main results

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.restrictTo_coRestrict`: it restricts to `P`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SubmodulePrimitives

open DCAG.AlgebraicGeometry.GabberColimit DCAG.AlgebraicGeometry.SubmoduleGlueOpens
open DCAG.AlgebraicGeometry.SubmoduleRestrict

variable {Y X : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {F : X.Modules}

/-- A function on `f ''ᵁ V` acts on the sections of `F` as its image under `appIso` acts on the
sections of `F.restrict f` over `V`. -/
theorem smul_eq_restrict_smul (V : Y.Opens) (r : Γ(X, f ''ᵁ V)) (x : Γ(F.restrict f, V)) :
    (F.smul r).asHom.hom x = ((f.appIso V).hom r) • x :=
  Scheme.Modules.smul_restrictAppIso_inv_apply f F V r x

/-- The sections of `P` over `V` are stable under the functions on `f ''ᵁ V`. The action is not
written `r • x`, since instance search does not identify `Γ(F, f ''ᵁ V)` with
`Γ(F.restrict f, V)`. -/
theorem smul_mem_obj (P : (F.restrict f).Submodule) (V : Y.Opens) (r : Γ(X, f ''ᵁ V))
    {x : Γ(F.restrict f, V)} (hx : x ∈ P.obj (op V)) :
    (F.smul r).asHom.hom x ∈ P.obj (op V) := by
  rw [smul_eq_restrict_smul f V r x]
  exact Submodule.smul_mem _ _ hx

/-- The sections of `F` over `U` that restrict into `P` over every open of `Y` with image inside
`U`, as a submodule. -/
def coRestrictObj (P : (F.restrict f).Submodule) (U : X.Opens) :
    Submodule Γ(X, U) Γ(F, U) where
  carrier := {s | ∀ (V : Y.Opens) (h : f ''ᵁ V ≤ U),
    F.presheaf.map (homOfLE h).op s ∈ P.obj (op V)}
  add_mem' := by
    intro a b ha hb V h
    rw [map_add]
    exact Submodule.add_mem _ (ha V h) (hb V h)
  zero_mem' := by
    intro V h
    rw [map_zero]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c s hs V h
    rw [F.map_smul (homOfLE h) c s]
    exact smul_mem_obj f P V _ (hs V h)

/-- The submodules `coRestrictObj f P U` as a submodule of the presheaf of modules. -/
def preCoRestrict (P : (F.restrict f).Submodule) : F.val.Submodule where
  obj U := coRestrictObj f P U.unop
  map {U U'} g := by
    rintro s hs V h
    have key := hs V (h.trans g.unop.le)
    rw [← res_valRes g.unop.le h s] at key
    exact key

/-- The submodule of `F` whose sections over `U` are those that restrict into `P` over every open of
`Y` with image inside `U`. -/
def coRestrict (P : (F.restrict f).Submodule) : F.Submodule where
  toSubmodule := preCoRestrict f P
  isSheaf := by
    intro U s hs V h
    refine P.isSheaf _ fun y hy ↦ ?_
    obtain ⟨W, i, hW, hyW⟩ := hs (f.base y) (h ⟨y, hy, rfl⟩)
    have hle : f ''ᵁ (V ⊓ f ⁻¹ᵁ W) ≤ W :=
      (f.image_mono inf_le_right).trans (f.image_preimage_le W)
    refine ⟨V ⊓ f ⁻¹ᵁ W, homOfLE inf_le_left, ?_, hy, hyW⟩
    change F.val.map (homOfLE (f.image_mono (inf_le_left : V ⊓ f ⁻¹ᵁ W ≤ V))).op
        (F.presheaf.map (homOfLE h).op s) ∈ P.obj (op (V ⊓ f ⁻¹ᵁ W))
    rw [valRes_res h (f.image_mono (inf_le_left : V ⊓ f ⁻¹ᵁ W ≤ V)) s]
    have hW' : F.presheaf.map (homOfLE i.le).op s ∈ coRestrictObj f P W := hW
    have key := hW' (V ⊓ f ⁻¹ᵁ W) hle
    rw [res_res F i.le hle s] at key
    exact key

/-- A section of `F` over `U` lies in `coRestrict f P` if and only if it restricts into `P` over
every open of `Y` with image inside `U`. -/
theorem mem_coRestrict_iff (P : (F.restrict f).Submodule) {U : X.Opens} (s : Γ(F, U)) :
    s ∈ (coRestrict f P).obj (op U) ↔
      ∀ (V : Y.Opens) (h : f ''ᵁ V ≤ U), F.presheaf.map (homOfLE h).op s ∈ P.obj (op V) :=
  Iff.rfl

/-- A section of `coRestrict f P` over `f ''ᵁ V` lies in `P` over `V`. -/
private theorem mem_of_mem_coRestrict_image (P : (F.restrict f).Submodule) (V : Y.Opens)
    {x : Γ(F, f ''ᵁ V)} (hx : x ∈ (coRestrict f P).obj (op (f ''ᵁ V))) : x ∈ P.obj (op V) :=
  res_self (F := F) (U := f ''ᵁ V) x ▸ hx V le_rfl

/-- The restriction of `coRestrict f P` to `Y` is `P`. -/
theorem restrictTo_coRestrict (P : (F.restrict f).Submodule) :
    restrictTo f (coRestrict f P) = P := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦ ?_)
  refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx V' h ↦ ?_⟩
  · exact mem_of_mem_coRestrict_image f P V.unop hx
  · exact P.map_mem (homOfLE ((f.image_le_image_iff V' V.unop).1 h)).op hx

end DCAG.AlgebraicGeometry.SubmodulePrimitives
