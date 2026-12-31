/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RightAdjointSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SheafSectionEssentiallySmall

/-!
# Natural maps out of the local sections of a right adjoint between sheaf categories

Let `L ⊣ G` be an adjunction between categories of sheaves of sets on two sites, `G` going from
sheaves on `(D, K)` to sheaves on `(C, J)`. For an object `U` of `C` the functor `F ↦ (G F)(U)` is
corepresented by `L(h_U)`, where `h_U` is the sheafified representable of `U`. Hence a family of
maps `(G F)(U) ⟶ F(Q)`, natural in `F`, is determined by its value at the universal section of
`G(L(h_U))`.

## Main definitions

* `DCAG.Sites.SheafSection.rightAdjointSectionEquiv`: the bijection `(G F)(U) ≃ (L(h_U) ⟶ F)`.
* `DCAG.Sites.SheafSection.universalSection`: the section of `G(L(h_U))` over `U` corresponding to
  the identity.

## Main results

* `DCAG.Sites.SheafSection.eq_app_universalSection`: a natural family is evaluation at the image
  of the universal section.
* `DCAG.Sites.SheafSection.natural_family_ext`: two natural families agree if `L(h_U)` has at most
  one section over `Q`.
* `DCAG.Sites.SheafSection.subsingleton_obj_of_subsingleton_hom`: this holds if `L` is left exact
  and every object has at most one morphism to `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u u' v v' w w'

namespace DCAG.Sites.SheafSection

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [LocallySmall.{w} C] [HasWeakSheafify J (Type w)]
  {L : Sheaf J (Type w) ⥤ Sheaf K (Type w')} {G : Sheaf K (Type w') ⥤ Sheaf J (Type w)}
  (adj : L ⊣ G) (U : Cᵒᵖ)

/-- Sections over `U` of `G F` are the morphisms to `F` from the image under `L` of the sheafified
representable of `U`. -/
noncomputable def rightAdjointSectionEquiv (F : Sheaf K (Type w')) :
    (G.obj F).obj.obj U ≃
      (L.obj ((presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)) ⟶ F) :=
  (sectionEquivSmall J U _).trans (adj.homEquiv _ _).symm

/-- The bijection `rightAdjointSectionEquiv` is natural in the sheaf. -/
theorem rightAdjointSectionEquiv_map {F F' : Sheaf K (Type w')} (g : F ⟶ F')
    (x : (G.obj F).obj.obj U) :
    rightAdjointSectionEquiv adj U F' ((G.map g).hom.app U x) =
      rightAdjointSectionEquiv adj U F x ≫ g := by
  dsimp only [rightAdjointSectionEquiv, Equiv.trans_apply]
  rw [sectionEquivSmall_comp, Adjunction.homEquiv_naturality_right_symm]

/-- The universal section: the section of `G(L(h_U))` over `U` corresponding to the identity. -/
noncomputable def universalSection :
    (G.obj (L.obj ((presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)))).obj.obj U :=
  (rightAdjointSectionEquiv adj U _).symm (𝟙 _)

/-- Every section of `G F` over `U` is the image of the universal section. -/
theorem map_universalSection {F : Sheaf K (Type w')}
    (g : L.obj ((presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)) ⟶ F) :
    (G.map g).hom.app U (universalSection adj U) =
      (rightAdjointSectionEquiv adj U F).symm g := by
  rw [Equiv.eq_symm_apply, rightAdjointSectionEquiv_map, universalSection,
    Equiv.apply_symm_apply, Category.id_comp]

/-- If `η_F : (G F)(U) ⟶ F(Q)` is natural in `F`, then its value at the section corresponding to `g
: L(h_U) ⟶ F` is the image under `g` of its value at the universal section. -/
theorem eq_app_universalSection {Q : Dᵒᵖ}
    (η : ∀ F : Sheaf K (Type w'), (G.obj F).obj.obj U → F.obj.obj Q)
    (hη : ∀ {F F' : Sheaf K (Type w')} (g : F ⟶ F') (x : (G.obj F).obj.obj U),
      η F' ((G.map g).hom.app U x) = g.hom.app Q (η F x))
    {F : Sheaf K (Type w')}
    (g : L.obj ((presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)) ⟶ F) :
    η F ((rightAdjointSectionEquiv adj U F).symm g) =
      g.hom.app Q (η _ (universalSection adj U)) := by
  rw [← map_universalSection, hη]

include adj in
/-- Two families `(G F)(U) ⟶ F(Q)` natural in `F` agree if `L(h_U)` has at most one section over
`Q`. -/
theorem natural_family_ext {Q : Dᵒᵖ}
    [Subsingleton
      ((L.obj ((presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U.unop))).obj.obj Q)]
    (η η' : ∀ F : Sheaf K (Type w'), (G.obj F).obj.obj U → F.obj.obj Q)
    (hη : ∀ {F F' : Sheaf K (Type w')} (g : F ⟶ F') (x : (G.obj F).obj.obj U),
      η F' ((G.map g).hom.app U x) = g.hom.app Q (η F x))
    (hη' : ∀ {F F' : Sheaf K (Type w')} (g : F ⟶ F') (x : (G.obj F).obj.obj U),
      η' F' ((G.map g).hom.app U x) = g.hom.app Q (η' F x))
    (F : Sheaf K (Type w')) (x : (G.obj F).obj.obj U) : η F x = η' F x := by
  obtain ⟨g, rfl⟩ := (rightAdjointSectionEquiv adj U F).symm.surjective x
  rw [eq_app_universalSection adj U η hη, eq_app_universalSection adj U η' hη',
    Subsingleton.elim (η _ (universalSection adj U)) (η' _ (universalSection adj U))]

/-- If `L` is left exact and every object has at most one morphism to `U`, then `L(h_U)` has at most
one section over every object. -/
theorem subsingleton_obj_of_subsingleton_hom [HasSheafify J (Type w)]
    [LocallySmall.{w'} D] [HasWeakSheafify K (Type w')] [PreservesFiniteLimits L]
    (hU : ∀ W : C, Subsingleton (W ⟶ U.unop)) (Q : Dᵒᵖ) :
    Subsingleton
      ((L.obj ((presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U.unop))).obj.obj Q) := by
  refine ⟨fun a b ↦ (sectionEquivSmall K Q _).injective ?_⟩
  have hmono : Mono (terminal.from (shrinkYoneda.{w}.obj U.unop)) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ (fun W ↦ ?_)
    rw [mono_iff_injective]
    intro x y _
    have := hU W.unop
    exact (equivShrink (W.unop ⟶ U.unop)).symm.injective (Subsingleton.elim _ _)
  have hterm : IsTerminal (L.obj ((presheafToSheaf J (Type w)).obj (⊤_ (Cᵒᵖ ⥤ Type w)))) :=
    IsTerminal.isTerminalObj L _ (IsTerminal.isTerminalObj _ _ terminalIsTerminal)
  have : Mono (L.map ((presheafToSheaf J (Type w)).map
      (terminal.from (shrinkYoneda.{w}.obj U.unop)))) := inferInstance
  exact (cancel_mono (L.map ((presheafToSheaf J (Type w)).map
    (terminal.from (shrinkYoneda.{w}.obj U.unop))))).1 (hterm.hom_ext _ _)

end DCAG.Sites.SheafSection
