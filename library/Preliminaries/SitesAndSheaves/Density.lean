/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Density.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Sheafification
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheafified representables

The sheafified Yoneda embedding sends an object `X` of a site to the sheafification `h_X^#` of the
presheaf that it represents. A morphism `h_X^# ⟶ F` into a sheaf of sets is the same as a section
of `F` over `X`.

## Main definitions

* `CategoryTheory.Sheaf.sheafifiedYoneda`: the functor `X ↦ h_X^#`.
* `CategoryTheory.Sheaf.sectionEquiv`: the bijection `Mor(h_X^#, F) ≃ F(X)`.
* `CategoryTheory.Sheaf.tautologicalSection`: the section of `h_X^#` over `X` corresponding to the
  identity.

## References

* [Stacks Project, Tag 0GLW](https://stacks.math.columbia.edu/tag/0GLW)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type max u v)]

/-- The sheafified Yoneda embedding `X ↦ h_X^#`. -/
noncomputable def sheafifiedYoneda : C ⥤ Sheaf J (Type max u v) :=
  uliftYoneda.{u} ⋙ presheafToSheaf J (Type max u v)

/-- The sheaf `h_X^#` is the sheafification of the presheaf represented by `X`. -/
@[simp, sga "4 V 2.4.1"]
theorem sheafifiedYoneda_obj (X : C) :
    (sheafifiedYoneda J).obj X = (presheafToSheaf J (Type max u v)).obj (uliftYoneda.{u}.obj X) :=
  rfl

/-- The map `h_g^#` is the sheafification of the map of representable presheaves induced by `g`. -/
@[simp]
theorem sheafifiedYoneda_map {X Y : C} (g : X ⟶ Y) :
    (sheafifiedYoneda J).map g = (presheafToSheaf J (Type max u v)).map (uliftYoneda.{u}.map g) :=
  rfl

/-- Yoneda's lemma for sheaves of sets: morphisms `h_X^# ⟶ F` are the sections of `F` over `X`. -/
@[sga "4 IV 8.2" "partial", sga "4 VIII 7.9.1"]
noncomputable def sectionEquiv {X : C} {F : Sheaf J (Type max u v)} :
    ((sheafifiedYoneda J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((sheafificationAdjunction J (Type max u v)).homEquiv (uliftYoneda.{u}.obj X) F).trans
    uliftYonedaEquiv.{u}

/-- Composing `α : h_X^# ⟶ F` with `β : F ⟶ G` applies `β` to the corresponding section. -/
theorem sectionEquiv_comp {X : C} {F G : Sheaf J (Type max u v)}
    (α : (sheafifiedYoneda J).obj X ⟶ F) (β : F ⟶ G) :
    sectionEquiv J (α ≫ β) = β.hom.app (op X) (sectionEquiv J α) :=
  congrArg (fun γ ↦ uliftYonedaEquiv.{u} γ)
    ((sheafificationAdjunction J (Type max u v)).homEquiv_naturality_right α β)

/-- Precomposing `α : h_X^# ⟶ F` with `h_i^#`, for `i : Y ⟶ X`, restricts the corresponding section
along `i`. -/
theorem sectionEquiv_map_comp {X Y : C} (i : Y ⟶ X) {F : Sheaf J (Type max u v)}
    (α : (sheafifiedYoneda J).obj X ⟶ F) :
    sectionEquiv J ((sheafifiedYoneda J).map i ≫ α) = F.obj.map i.op (sectionEquiv J α) :=
  (congrArg (fun β : uliftYoneda.{u}.obj Y ⟶ (sheafToPresheaf J (Type max u v)).obj F ↦
      uliftYonedaEquiv.{u} β)
    ((sheafificationAdjunction J (Type max u v)).homEquiv_naturality_left (uliftYoneda.{u}.map i)
      (show (presheafToSheaf J (Type max u v)).obj (uliftYoneda.{u}.obj X) ⟶ F from α))).trans
    (uliftYonedaEquiv_naturality
      ((sheafificationAdjunction J (Type max u v)).homEquiv (uliftYoneda.{u}.obj X) F α) i.op).symm

/-- The image of a section under `β : F ⟶ G` corresponds to the composite with `β`. -/
theorem sectionEquiv_symm_comp {X : C} {F G : Sheaf J (Type max u v)} (β : F ⟶ G)
    (x : F.obj.obj (op X)) :
    (sectionEquiv J).symm (β.hom.app (op X) x) = (sectionEquiv J).symm x ≫ β := by
  rw [Equiv.symm_apply_eq, sectionEquiv_comp, Equiv.apply_symm_apply]

/-- The restriction of a section along `i : Y ⟶ X` corresponds to the composite with `h_i^#`. -/
theorem sectionEquiv_symm_map {X Y : C} (i : Y ⟶ X) {F : Sheaf J (Type max u v)}
    (x : F.obj.obj (op X)) :
    (sectionEquiv J).symm (F.obj.map i.op x) =
      (sheafifiedYoneda J).map i ≫ (sectionEquiv J).symm x := by
  rw [Equiv.symm_apply_eq, sectionEquiv_map_comp, Equiv.apply_symm_apply]

/-- The section of `h_X^#` over `X` that corresponds to the identity. It is an abbreviation, so that
the lemmas on `sectionEquiv` apply to it. -/
noncomputable abbrev tautologicalSection (X : C) :
    ((sheafifiedYoneda J).obj X).obj.obj (op X) :=
  sectionEquiv J (𝟙 ((sheafifiedYoneda J).obj X))

/-- The restriction of the tautological section of `h_X^#` along `g : Y ⟶ X` is the section
corresponding to `h_g^#`. -/
theorem map_op_tautologicalSection {X Y : C} (g : Y ⟶ X) :
    ((sheafifiedYoneda J).obj X).obj.map g.op (tautologicalSection J X) =
      sectionEquiv J ((sheafifiedYoneda J).map g) := by
  rw [← Category.comp_id ((sheafifiedYoneda J).map g), sectionEquiv_map_comp]

end CategoryTheory.Sheaf
