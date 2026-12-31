/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Pullback/SectionsAndStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# Sections and stalks of an inverse image sheaf

Let `f : X ⟶ Y` be a continuous map and `F` a sheaf on `Y` with values in a concrete category,
such as rings or abelian groups.

## Main definitions

* `DCAG.Topology.ambientStalkHom`: the canonical morphism `F_{f(x)} ⟶ (f⁻¹F)_x`.
* `DCAG.Topology.ambientSection`: the canonical morphism `F(U) ⟶ (f⁻¹F)(V)` for `V ⊆ f⁻¹(U)`.

## Main results

* `DCAG.Topology.isIso_ambientStalkHom`: `F_{f(x)} ⟶ (f⁻¹F)_x` is an isomorphism.
* `DCAG.Topology.germ_ambientSection`: these morphisms are compatible with germs.
* `DCAG.Topology.exists_ambientSection_germ`: every element of `(f⁻¹F)_x` comes from a section of
  `F` near `f(x)`.

## References

* [Stacks Project, Tag 008H](https://stacks.math.columbia.edu/tag/008H)
* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

namespace DCAG.Topology

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]
variable [HasColimits C] [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable {X Y : TopCat.{v}} (f : X ⟶ Y)

/-- The inverse image of the presheaf of a sheaf. It is an abbreviation, so that the lemmas on the
pullback of presheaves apply. -/
abbrev inverseImagePresheaf (F : Y.Sheaf C) : X.Presheaf C :=
  (Presheaf.pullback C f).obj F.presheaf

/-- The presheaf of `f⁻¹F` is the sheafification of the inverse image of the presheaf of `F`. -/
def sheafPullbackPresheafIso (F : Y.Sheaf C) :
    ((TopCat.Sheaf.pullback C f).obj F).presheaf ≅
      CategoryTheory.sheafify (Opens.grothendieckTopology X) (inverseImagePresheaf f F) :=
  (TopCat.Sheaf.forget C X).mapIso ((TopCat.Sheaf.pullbackIso C f).app F)

/-- The canonical morphism `F_{f(x)} ⟶ (f⁻¹F)_x`. -/
def ambientStalkHom (F : Y.Sheaf C) (x : X) :
    F.presheaf.stalk (f x) ⟶ ((TopCat.Sheaf.pullback C f).obj F).presheaf.stalk x :=
  Presheaf.stalkPullbackHom C f F.presheaf x ≫
    (Presheaf.stalkFunctor C x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (inverseImagePresheaf f F)) ≫
    (Presheaf.stalkFunctor C x).map (sheafPullbackPresheafIso f F).inv

/-- The canonical morphism `F_{f(x)} ⟶ (f⁻¹F)_x` is an isomorphism. -/
instance isIso_ambientStalkHom (F : Y.Sheaf C) (x : X) : IsIso (ambientStalkHom f F x) := by
  have h₁ : IsIso (Presheaf.stalkPullbackHom C f F.presheaf x) :=
    (Presheaf.stalkPullbackIso C f F.presheaf x).isIso_hom
  have h₂ : IsIso ((Presheaf.stalkFunctor C x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (inverseImagePresheaf f F))) :=
    Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C _
  have h₃ : IsIso ((Presheaf.stalkFunctor C x).map (sheafPullbackPresheafIso f F).inv) :=
    inferInstance
  dsimp only [ambientStalkHom]
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' h₂ h₃)

/-- The canonical morphism `F(U) ⟶ (f⁻¹F)(V)` for `V ⊆ f⁻¹(U)`. -/
def ambientSection (F : Y.Sheaf C) {U : Opens Y} {V : Opens X}
    (h : V ≤ (Opens.map f).obj U) :
    F.presheaf.obj (op U) ⟶ ((TopCat.Sheaf.pullback C f).obj F).presheaf.obj (op V) :=
  ((Presheaf.pullbackPushforwardAdjunction C f).unit.app F.presheaf).app (op U) ≫
    (inverseImagePresheaf f F).map (homOfLE h).op ≫
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      (inverseImagePresheaf f F)).app (op V) ≫
    (sheafPullbackPresheafIso f F).inv.app (op V)

/-- The morphism `F_{f(x)} ⟶ (f⁻¹F)_x` sends the germ of `s` to the germ of the image of `s` in
`(f⁻¹F)(V)`. -/
theorem germ_ambientSection (F : Y.Sheaf C) {U : Opens Y} {V : Opens X}
    (h : V ≤ (Opens.map f).obj U) (x : X) (hx : x ∈ V)
    (s : ToType (F.presheaf.obj (op U))) :
    ((TopCat.Sheaf.pullback C f).obj F).presheaf.germ V x hx (ambientSection f F h s) =
      ambientStalkHom f F x (F.presheaf.germ U (f x) (h hx) s) := by
  simp only [ambientSection, ambientStalkHom]
  simp only [ConcreteCategory.comp_apply]
  rw [← Presheaf.stalkFunctor_map_germ_apply, ← Presheaf.stalkFunctor_map_germ_apply,
    Presheaf.germ_res_apply]
  have key := ConcreteCategory.congr_hom
    (Presheaf.germ_stalkPullbackHom C f F.presheaf x U (h hx)) s
  simp only [ConcreteCategory.comp_apply] at key
  exact (congrArg _ (congrArg _ key.symm)).trans (ConcreteCategory.comp_apply _ _ _).symm

/-- A section `s ∈ F(U)` and its restriction to `U' ⊆ U` have the same image in `(f⁻¹F)(V)`. -/
theorem ambientSection_map_apply (F : Y.Sheaf C) {U U' : Opens Y} {V : Opens X} (m : U' ⟶ U)
    (h : V ≤ (Opens.map f).obj U') (h' : V ≤ (Opens.map f).obj U)
    (s : ToType (F.presheaf.obj (op U))) :
    ambientSection f F h (F.presheaf.map m.op s) = ambientSection f F h' s := by
  have hnat := ConcreteCategory.congr_hom
    (((Presheaf.pullbackPushforwardAdjunction C f).unit.app F.presheaf).naturality m.op) s
  simp only [Functor.id_obj, ConcreteCategory.comp_apply] at hnat
  have hres : ((Presheaf.pullback C f ⋙ Presheaf.pushforward C f).obj F.presheaf).map m.op ≫
      (inverseImagePresheaf f F).map (homOfLE h).op =
      (inverseImagePresheaf f F).map (homOfLE h').op := by
    change (inverseImagePresheaf f F).map ((Opens.map f).op.map m.op) ≫ _ = _
    rw [← Functor.map_comp]
    exact congrArg _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hcomp : ∀ w, (inverseImagePresheaf f F).map (homOfLE h).op
        (((Presheaf.pullback C f ⋙ Presheaf.pushforward C f).obj F.presheaf).map m.op w) =
      (inverseImagePresheaf f F).map (homOfLE h').op w := fun w ↦
    (ConcreteCategory.comp_apply _ _ w).symm.trans (ConcreteCategory.congr_hom hres w)
  simp only [ambientSection, ConcreteCategory.comp_apply]
  exact congrArg _ (congrArg _ ((congrArg _ hnat).trans (hcomp _)))

/-- The morphism `F(U) ⟶ (f⁻¹F)(V)` is the restriction to `U'` followed by `F(U') ⟶ (f⁻¹F)(V)`. -/
theorem ambientSection_map (F : Y.Sheaf C) {U U' : Opens Y} {V : Opens X} (m : U' ⟶ U)
    (h : V ≤ (Opens.map f).obj U') (h' : V ≤ (Opens.map f).obj U) :
    F.presheaf.map m.op ≫ ambientSection f F h = ambientSection f F h' :=
  ConcreteCategory.hom_ext _ _ fun s ↦
    (ConcreteCategory.comp_apply _ _ s).trans (ambientSection_map_apply f F m h h' s)

/-- Every element of `(f⁻¹F)_x` is the image of the germ of a section of `F` on a neighbourhood of
`f(x)`. -/
theorem exists_ambientSection_germ (F : Y.Sheaf C) (x : X)
    (t : ToType (((TopCat.Sheaf.pullback C f).obj F).presheaf.stalk x)) :
    ∃ (U : Opens Y) (hU : f x ∈ U) (s : ToType (F.presheaf.obj (op U))),
      ambientStalkHom f F x (F.presheaf.germ U (f x) hU s) = t := by
  obtain ⟨t', rfl⟩ := (ConcreteCategory.bijective_of_isIso (ambientStalkHom f F x)).2 t
  obtain ⟨U, hU, s, rfl⟩ := F.presheaf.exists_germ_eq t'
  exact ⟨U, hU, s, rfl⟩

/-- The canonical map `F_{f(x)} → (f⁻¹F)_x` is injective. -/
theorem ambientStalkHom_injective (F : Y.Sheaf C) (x : X) :
    Function.Injective (ambientStalkHom f F x) :=
  (ConcreteCategory.bijective_of_isIso (ambientStalkHom f F x)).1

end

end DCAG.Topology
