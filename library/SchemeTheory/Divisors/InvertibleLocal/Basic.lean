/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleLocal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence

/-!
# Invertibility of a module on a scheme is local on the base

Let `X` be a scheme, let `L` be a sheaf of `𝒪_X`-modules and let `U i` be a family of opens covering
`X`. If each restriction `L|_{U i}` is invertible on the open subscheme `U i`, then `L` is
invertible. This is not visible from the definition, by which `L` is invertible if the functor
`- ⊗ L` is an equivalence of the category of modules on `X` ([Stacks, Tag 01CS]).

An invertible module on a scheme is trivial on the members of an open cover
(`DCAG.Modules.exists_restrict_iso_unit_of_isInvertible`), and a module that is trivial on the
members of a cover is invertible
(`DCAG.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit`). So the opens that trivialize
the `L|_{U i}` cover `X` and trivialize `L`.

## Main definitions

* `DCAG.Modules.restrictIsoUnitOfImage`: a trivialization of `L|_U` on an open `V` of `U`, read as a
  trivialization of `L` on the open `U.ι ''ᵁ V` of `X`.

## Main results

* `DCAG.Modules.exists_mem_restrict_iso_unit_of_isInvertible_restrict`: if `L|_U` is invertible then
  every point of `U` has an open neighbourhood inside `U` on which `L` is isomorphic to the
  structure sheaf.
* `DCAG.Modules.isInvertible_of_isInvertible_restrict_of_iSup_eq_top`: a module whose restriction to
  each member of an open cover is invertible is invertible.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.Modules

variable {X : Scheme.{u}}

/-! ### Pushing a trivialization out of an open subscheme -/

/-- **A trivialization on an open of an open subscheme, read on the image open.**  Let `U` be an
open of the scheme `X` and `V` an open of the open subscheme `U`.  A trivialization of
`(L|_U)|_V` is a trivialization of `L` on the open `U.ι ''ᵁ V` of `X`, because
`Scheme.Hom.isoImage` identifies `V` with `U.ι ''ᵁ V` over `X`.

This is the step that lets local data produced inside an open subscheme be collected on the
ambient scheme, where clause 1 of [Stacks, Tag 0B8M] can be applied. -/
noncomputable def restrictIsoUnitOfImage (U : X.Opens) (V : U.toScheme.Opens) (L : X.Modules)
    (e : Scheme.Modules.restrict (Scheme.Modules.restrict L U.ι) V.ι ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf) :
    Scheme.Modules.restrict L (U.ι ''ᵁ V).ι ≅
      SheafOfModules.unit (U.ι ''ᵁ V).toScheme.ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorCongr
        (Scheme.Hom.isoImage_inv_ι U.ι V)).app L).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (U.ι.isoImage V).inv (V.ι ≫ U.ι)).app L ≪≫
    (Scheme.Modules.restrictFunctor (U.ι.isoImage V).inv).mapIso
      ((Scheme.Modules.restrictFunctorComp V.ι U.ι).app L ≪≫ e) ≪≫
    Scheme.Modules.restrictUnitIso (U.ι.isoImage V).inv

/-! ### From local invertibility to local triviality -/

/-- A point of a space lies in some member of a family of opens whose supremum is `⊤`. -/
private theorem mem_iSup_of_eq_top {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    {V : ι → Opens Y} (h : (⨆ i, V i) = ⊤) (y : Y) : ∃ i, y ∈ V i :=
  Opens.mem_iSup.mp (h ▸ Opens.mem_top y)

/-- **An invertible restriction trivializes in a neighbourhood of every point of the open.**  If
`L|_U` is invertible on the open subscheme `U`, every point of `U` has an open neighbourhood
`W ≤ U` in `X` with `L|_W` isomorphic to `𝒪_W`.

This is clause 2 of [Stacks, Tag 0B8M], applied on `U.toScheme` and transported back to `X` by
`restrictIsoUnitOfImage`. -/
theorem exists_mem_restrict_iso_unit_of_isInvertible_restrict (L : X.Modules) (U : X.Opens)
    (hL : DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
      (Scheme.Modules.restrict L U.ι))
    (x : X) (hx : x ∈ U) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ U ∧
      Nonempty (Scheme.Modules.restrict L W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf) := by
  have : DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf
      (structureSheafRing U.toScheme.toRingedSpace).property
      (Scheme.Modules.restrict L U.ι) := hL
  obtain ⟨V, hV, hiso⟩ :=
    exists_restrict_iso_unit_of_isInvertible (Scheme.Modules.restrict L U.ι)
  obtain ⟨y, hy⟩ := mem_iSup_of_eq_top hV (⟨x, hx⟩ : U.toScheme)
  exact ⟨U.ι ''ᵁ V y, ⟨⟨x, hx⟩, hy, rfl⟩, U.ι_image_le (V y),
    ⟨restrictIsoUnitOfImage U (V y) L (hiso y).some⟩⟩

/-! ### Invertibility is local on the base -/

/-- **Invertibility of a module on a scheme is local on the base.**  If the restriction of `L`
to each member of a family of opens with supremum `⊤` is invertible, then `L` is invertible. -/
theorem isInvertible_of_isInvertible_restrict_of_iSup_eq_top (L : X.Modules) {ι : Type*}
    (U : ι → X.Opens) (hU : (⨆ i, U i) = ⊤)
    (hL : ∀ i, DCAG.SheafOfModules.IsInvertible (U i).toScheme.presheaf
      (U i).toScheme.ringCatSheaf.2 (Scheme.Modules.restrict L (U i).ι)) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := by
  have key : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      Nonempty (Scheme.Modules.restrict L W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf) := by
    intro x
    obtain ⟨i, hi⟩ := mem_iSup_of_eq_top hU x
    obtain ⟨W, hxW, -, hW⟩ :=
      exists_mem_restrict_iso_unit_of_isInvertible_restrict L (U i) (hL i) x hi
    exact ⟨W, hxW, hW⟩
  choose W hxW hiso using key
  refine DCAG.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit
    X.presheaf X.ringCatSheaf.2 L (X := W) ?_
    fun x => ⟨overIsoUnitOfRestrictIsoUnit L (W x) (hiso x).some⟩
  exact (Opens.coversTop_iff _ _).2
    (IsOpenCover.mk (top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hxW x⟩))

end DCAG.Modules

end
