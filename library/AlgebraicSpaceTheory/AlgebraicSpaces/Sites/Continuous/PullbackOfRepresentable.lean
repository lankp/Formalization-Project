/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Continuous/PullbackOfRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# The sheaf pullback of a representable sheaf

Let `u : C ⥤ D` be a continuous functor of sites.  The left adjoint of the push-forward of sheaves
takes the sheafification of `h_U` to the sheafification of `h_{u U}`, naturally in `U`: both
represent the functor `G ↦ G (u U)` on sheaves on `D`.

## Main definitions

* `CategoryTheory.Functor.sheafPullbackYonedaIso`: the isomorphism.

## References

* [Stacks Project, Tag 04D3](https://stacks.math.columbia.edu/tag/04D3)
-/

@[expose] public section

open Opposite

universe w v u₁ u₂

namespace CategoryTheory

/-- The sheafification of `h_X` represents the functor `F ↦ F X` on sheaves. -/
noncomputable def GrothendieckTopology.corepresentableByPresheafToSheafYoneda {C : Type u₁}
    [Category.{v} C] (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)] (X : C) :
    (sheafToPresheaf J (Type v) ⋙ (evaluation _ _).obj (op X)).CorepresentableBy
      ((presheafToSheaf J (Type v)).obj (yoneda.obj X)) where
  homEquiv := ((sheafificationAdjunction J (Type v)).homEquiv _ _).trans yonedaEquiv
  homEquiv_comp g f := by
    rw [Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
    exact yonedaEquiv_comp _ _

/-- The bijection of `corepresentableByPresheafToSheafYoneda` is natural in `X`. -/
theorem GrothendieckTopology.corepresentableByPresheafToSheafYoneda_homEquiv_map_comp
    {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)]
    {X Y : C} (g : X ⟶ Y) {F : Sheaf J (Type v)}
    (s : (presheafToSheaf J (Type v)).obj (yoneda.obj Y) ⟶ F) :
    (J.corepresentableByPresheafToSheafYoneda X).homEquiv
        ((presheafToSheaf J (Type v)).map (yoneda.map g) ≫ s) =
      F.obj.map g.op ((J.corepresentableByPresheafToSheafYoneda Y).homEquiv s) := by
  exact (congrArg yonedaEquiv ((sheafificationAdjunction J (Type v)).homEquiv_naturality_left
    (yoneda.map g) s)).trans (yonedaEquiv_naturality _ _).symm

namespace Functor

/-- The canonical isomorphism of two objects that corepresent a functor takes the universal element
of one to that of the other. -/
theorem CorepresentableBy.homEquiv_uniqueUpToIso_hom {C : Type u₁} [Category.{v} C]
    {F : C ⥤ Type w} {X X' : C} (e : F.CorepresentableBy X) (e' : F.CorepresentableBy X') :
    e.homEquiv (e.uniqueUpToIso e').hom = e'.homEquiv (𝟙 X') :=
  e.homEquiv.apply_symm_apply (e'.homEquiv (𝟙 X'))

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D] (u : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [HasWeakSheafify J (Type v)] [HasWeakSheafify K (Type v)]
  [(u.sheafPushforwardContinuous (Type v) J K).IsRightAdjoint]

omit [HasWeakSheafify K (Type v)] in
/-- The pullback of the sheafification of `h_U` represents the functor `G ↦ G (u U)` on sheaves. -/
noncomputable def corepresentableBySheafPullback (U : C) :
    (sheafToPresheaf K (Type v) ⋙ (evaluation _ _).obj (op (u.obj U))).CorepresentableBy
      ((u.sheafPullback (Type v) J K).obj ((presheafToSheaf J (Type v)).obj (yoneda.obj U))) where
  homEquiv := ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv _ _).trans
    (J.corepresentableByPresheafToSheafYoneda U).homEquiv
  homEquiv_comp g f := (congrArg (J.corepresentableByPresheafToSheafYoneda U).homEquiv
    ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv_naturality_right f g)).trans
      ((J.corepresentableByPresheafToSheafYoneda U).homEquiv_comp _ _)

omit [HasWeakSheafify K (Type v)] in
/-- The bijection of `corepresentableBySheafPullback` is natural in `U`. -/
theorem corepresentableBySheafPullback_homEquiv_map_comp {U V : C} (g : U ⟶ V)
    {G : Sheaf K (Type v)} (s : (u.sheafPullback (Type v) J K).obj
      ((presheafToSheaf J (Type v)).obj (yoneda.obj V)) ⟶ G) :
    (u.corepresentableBySheafPullback J K U).homEquiv ((u.sheafPullback (Type v) J K).map
        ((presheafToSheaf J (Type v)).map (yoneda.map g)) ≫ s) =
      G.obj.map (u.map g).op ((u.corepresentableBySheafPullback J K V).homEquiv s) :=
  (congrArg (J.corepresentableByPresheafToSheafYoneda U).homEquiv
    ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv_naturality_left
      ((presheafToSheaf J (Type v)).map (yoneda.map g)) s)).trans
    (J.corepresentableByPresheafToSheafYoneda_homEquiv_map_comp g _)

/-- The pullback of the sheafification of `h_U` is the sheafification of `h_{u U}`, naturally in
`U`. -/
@[stacks 04D3]
noncomputable def sheafPullbackYonedaIso :
    yoneda ⋙ presheafToSheaf J (Type v) ⋙ u.sheafPullback (Type v) J K ≅
      u ⋙ yoneda ⋙ presheafToSheaf K (Type v) :=
  NatIso.ofComponents
    (fun U ↦ (u.corepresentableBySheafPullback J K U).uniqueUpToIso
      (K.corepresentableByPresheafToSheafYoneda (u.obj U))) fun {U V} g ↦ by
    refine (u.corepresentableBySheafPullback J K U).homEquiv.injective ?_
    refine (u.corepresentableBySheafPullback_homEquiv_map_comp J K g _).trans ?_
    refine Eq.trans ?_ ((u.corepresentableBySheafPullback J K U).homEquiv_comp _ _).symm
    have hU := (u.corepresentableBySheafPullback J K U).homEquiv_uniqueUpToIso_hom
      (K.corepresentableByPresheafToSheafYoneda (u.obj U))
    have hV := (u.corepresentableBySheafPullback J K V).homEquiv_uniqueUpToIso_hom
      (K.corepresentableByPresheafToSheafYoneda (u.obj V))
    refine (congrArg (((presheafToSheaf K (Type v)).obj
      (yoneda.obj (u.obj V))).obj.map (u.map g).op) hV).trans ?_
    refine Eq.trans ?_ (congrArg ((sheafToPresheaf K (Type v) ⋙ (evaluation _ _).obj
      (op (u.obj U))).map ((presheafToSheaf K (Type v)).map (yoneda.map (u.map g)))) hU).symm
    refine (K.corepresentableByPresheafToSheafYoneda_homEquiv_map_comp (u.map g) _).symm.trans ?_
    refine Eq.trans ?_ ((K.corepresentableByPresheafToSheafYoneda (u.obj U)).homEquiv_comp _ _)
    let k := (presheafToSheaf K (Type v)).map (yoneda.map (u.map g))
    exact congrArg (K.corepresentableByPresheafToSheafYoneda (u.obj U)).homEquiv
      ((Category.comp_id k).trans (Category.id_comp k).symm)

end Functor

end CategoryTheory
