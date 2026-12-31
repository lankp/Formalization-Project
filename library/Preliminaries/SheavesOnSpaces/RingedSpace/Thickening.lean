/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/Thickening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Units of adjunctions out of an abelian category

## Main results

* `AlgebraicGeometry.RingedSpaceThickening.epi_unit_app_of_isIso_unit_app_image`: let `L ⊣ R` be
  an adjunction out of an abelian category with unit `η`. If `η` is an isomorphism at the image of
  `η_A`, then `η_A` is an epimorphism.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.RingedSpaceThickening

/-- Let `L ⊣ R` be an adjunction out of an abelian category with unit `η`. If `η` is an
isomorphism at the image of `η_A`, then `η_A` is an epimorphism. -/
lemma epi_unit_app_of_isIso_unit_app_image {C : Type*} {D : Type*} [Category C]
    [Category D] [Abelian C] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A : C)
    (h : IsIso (adj.unit.app (Abelian.image (adj.unit.app A)))) :
    Epi (adj.unit.app A) := by
  set n := adj.unit.app A with hn
  set e := Abelian.image.ι n with he
  set p := Abelian.factorThruImage n with hp
  set β := R.map (L.map p) ≫ inv (adj.unit.app (Abelian.image n)) with hβ
  have hnat : e ≫ adj.unit.app (R.obj (L.obj A)) =
      adj.unit.app (Abelian.image n) ≫ R.map (L.map e) := adj.unit.naturality e
  have hkey : β ≫ e ≫ adj.unit.app (R.obj (L.obj A)) = R.map (L.map n) := by
    rw [hnat, hβ, Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp,
      ← Functor.map_comp, hp, he, Abelian.image.fac]
  have hsplit : β ≫ e = 𝟙 (R.obj (L.obj A)) := by
    refine (Category.comp_id (β ≫ e)).symm.trans ((congrArg ((β ≫ e) ≫ ·)
      (adj.right_triangle_components (L.obj A)).symm).trans ?_)
    rw [Category.assoc, reassoc_of% hkey, ← Functor.map_comp, adj.left_triangle_components,
      R.map_id]
  have : IsSplitEpi e := IsSplitEpi.mk' ⟨β, hsplit⟩
  have hcomp : Epi (p ≫ e) := epi_comp _ _
  rwa [hp, he, Abelian.image.fac] at hcomp

end AlgebraicGeometry.RingedSpaceThickening
