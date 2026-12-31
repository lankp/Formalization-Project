/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardGroup/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic

/-!
# Modules trivialized by a section on an open covering

## Main results

* `DCAG.SheafOfModules.bijective_app_of_bijective_on_cover`: a morphism of sheaves of modules is
  bijective on sections if it is so over every open subset of the members of a covering.
* `DCAG.SheafOfModules.nonempty_iso_unit_of_bijective_smul_on_cover`: if multiplication by a global
  section of `L` is bijective over every open subset of the members of a covering, then `L` is
  isomorphic to the structure sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe v u w

namespace DCAG.SheafOfModules

/-! ### Trivializing sections -/

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The morphism `𝒪 ⟶ L` of a global section `s` is bijective over `A` if and only if multiplication
by `s` is. -/
theorem bijective_unitHomEquiv_symm_val_app_iff (L : SheafOfModules.{w} R) (s : L.val.sections)
    (A : Cᵒᵖ) :
    Function.Bijective ((L.unitHomEquiv.symm s).val.app A).hom ↔
      Function.Bijective fun c : R.obj.obj A ↦ c • s.eval A := Iff.rfl

end Site

section RingedSpace

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- A morphism of sheaves of modules is bijective on sections if it is so over every open subset of
the members of a covering. -/
theorem bijective_app_of_bijective_on_cover
    {M N : SheafOfModules.{u} (structureSheafRing X)} (φ : M ⟶ N)
    {ι : Type*} (W : ι → Opens X.carrier) (hW : IsOpenCover W)
    (hφ : ∀ (i : ι) (V : Opens X.carrier), V ≤ W i → Function.Bijective (φ.val.app (op V)).hom)
    (V : Opens X.carrier) : Function.Bijective (φ.val.app (op V)).hom := by
  have hB : Opens.IsBasis
      (Set.range (Subtype.val : {V : Opens X.carrier | ∃ i, V ≤ W i} → Opens X.carrier)) := by
    rw [Subtype.range_coe_subtype]
    refine Opens.isBasis_iff_nbhd.mpr fun {V x} hx ↦ ?_
    obtain ⟨i, hi⟩ := hW.exists_mem x
    exact ⟨V ⊓ W i, ⟨i, inf_le_right⟩, ⟨hx, hi⟩, inf_le_left⟩
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨M.val.presheaf, SheafOfModules.isSheaf M⟩
  let G : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨N.val.presheaf, SheafOfModules.isSheaf N⟩
  let ψ : F ⟶ G := ⟨(PresheafOfModules.toPresheaf _).map φ.val⟩
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB
    (fun ⟨V, i, hi⟩ ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (hφ i V hi))
  exact (ConcreteCategory.isIso_iff_bijective
    (((TopCat.Sheaf.forget AddCommGrpCat X.carrier).map ψ).app (op V))).mp inferInstance

/-- If multiplication by a global section of `L` is bijective over every open subset of the members
of a covering, then `L` is isomorphic to the structure sheaf. -/
theorem nonempty_iso_unit_of_bijective_smul_on_cover {ι : Type*} (s : L.val.sections)
    (W : ι → Opens X.carrier) (hW : IsOpenCover W)
    (hs : ∀ (i : ι) (V : Opens X.carrier), V ≤ W i →
      Function.Bijective fun c : X.presheaf.obj (op V) ↦ c • s.eval (op V)) :
    Nonempty (L ≅ SheafOfModules.unit (structureSheafRing X)) := by
  have h : IsIso (L.unitHomEquiv.symm s) := by
    refine isIso_of_isIso_val_app _ fun A ↦ ?_
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    exact bijective_app_of_bijective_on_cover (L.unitHomEquiv.symm s) W hW
      (fun i V hV ↦ (bijective_unitHomEquiv_symm_val_app_iff L s (op V)).2 (hs i V hV)) A.unop
  exact ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) h).symm⟩

/-- Restriction of sections is linear over the structure sheaf. -/
theorem map_smul_restrict {V W : Opens X.carrier} (h : V ≤ W) (c : X.presheaf.obj (op W))
    (x : L.val.obj (op W)) :
    L.val.map (homOfLE h).op (c • x)
      = (X.presheaf.map (homOfLE h).op c) • L.val.map (homOfLE h).op x :=
  L.val.map_smul _ _ _

/-- Two restrictions of a section are the restriction to the smaller open set. -/
theorem map_restrict_comp {P Q R : Opens X.carrier} (hQP : Q ≤ P) (hPR : P ≤ R)
    (a : L.val.obj (op R)) :
    L.val.map (homOfLE hQP).op (L.val.map (homOfLE hPR).op a)
      = L.val.map (homOfLE (hQP.trans hPR)).op a := by
  rw [← L.val.map_comp_apply]
  exact L.val.congr_map_apply (Subsingleton.elim _ _) a

end RingedSpace

end DCAG.SheafOfModules

end
