/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom

/-!
# The global sections of the internal Hom

Let `F` and `G` be presheaves of modules over a presheaf of commutative rings on a category.

## Main definitions

* `internalHomEval`: the evaluation of a section of the internal Hom at a section of `F`.
* `homOfSections`, `sectionsOfHom`: the global sections of the internal Hom are the morphisms `F ⟶
  G`.

## Main results

* `existsUnique_hom_of_isCompatible`: a compatible family of morphisms on objects that cover the
  site comes from a unique morphism `F ⟶ G`, if `G` is a sheaf.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 04TT](https://stacks.math.columbia.edu/tag/04TT)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u t w

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat)
  (F G : PresheafOfModules.{t} (DCAG.ringPresheaf O))

/-- The evaluation of a section `F|_U ⟶ G|_U` of the internal Hom at a section of `F` over `U`. -/
public noncomputable def internalHomEval (U : Cᵒᵖ) (α : (internalHom O F G).obj U)
    (x : F.obj U) : G.obj U :=
  (α.app (op (Over.mk (𝟙 U.unop)))).hom x

/-- The evaluation commutes with the restriction maps. -/
public theorem internalHomEval_naturality {U V : Cᵒᵖ} (i : U ⟶ V)
    (α : (internalHom O F G).obj U) (x : F.obj U) :
    internalHomEval O F G V (ConcreteCategory.hom ((internalHom O F G).map i) α)
        ((F.map i).hom x) =
      (G.map i).hom (internalHomEval O F G U α x) :=
  PresheafOfModules.naturality_apply α
    (Over.homMk i.unop (by simp) :
      Over.mk (𝟙 V.unop ≫ i.unop) ⟶ Over.mk (𝟙 U.unop)).op x

/-- The morphism `F ⟶ G` of a global section of the internal Hom. -/
public noncomputable def homOfSections (s : (internalHom O F G).sections) : F ⟶ G where
  app U := ModuleCat.ofHom
    { toFun := fun x => internalHomEval O F G U (s.val U) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x =>
        ((s.val U).app (op (Over.mk (𝟙 U.unop)))).hom.map_smul a x }
  naturality {U V} i := by
    ext x
    exact ((congrArg (fun β => internalHomEval O F G V β ((F.map i).hom x))
      (PresheafOfModules.sections_property s i)).symm.trans
      (internalHomEval_naturality O F G i (s.val U) x))

/-- The global section of the internal Hom of a morphism `F ⟶ G`. -/
public noncomputable def sectionsOfHom (φ : F ⟶ G) : (internalHom O F G).sections :=
  PresheafOfModules.sectionsMk (fun U => (restrFun O U.unop).map φ) (fun _ _ _ => rfl)

/-- The morphism of the global section of `φ` is `φ`. -/
public theorem homOfSections_sectionsOfHom (φ : F ⟶ G) :
    homOfSections O F G (sectionsOfHom O F G φ) = φ := rfl

/-- The global section of the morphism of `s` is `s`. -/
public theorem sectionsOfHom_homOfSections (s : (internalHom O F G).sections) :
    sectionsOfHom O F G (homOfSections O F G s) = s := by
  apply PresheafOfModules.sections_ext
  intro U
  apply (PresheafOfModules.toPresheaf (ORestr O U.unop)).map_injective
  exact congrFun (congrArg Subtype.val
    ((presheafHomSectionsEquiv F.presheaf G.presheaf).left_inv
      ⟨fun V => (PresheafOfModules.toPresheaf (ORestr O V.unop)).map (s.val V),
        fun {_ Y} f => congrArg
          (fun α => (PresheafOfModules.toPresheaf (ORestr O Y.unop)).map α) (s.2 f)⟩)) U

/-- If `G` is a sheaf, then the presheaf of sets underlying the internal Hom is a sheaf. -/
public theorem internalHom_isSheaf_forget {J : GrothendieckTopology C}
    (hG : Presheaf.IsSheaf J G.presheaf) :
    Presheaf.IsSheaf J ((internalHom O F G).presheaf ⋙ CategoryTheory.forget _) :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ _ (internalHom_isSheaf O F G hG)

/-- The restriction map of the presheaf of types of sections of the internal hom is `homRestr`. -/
public theorem internalHomForget_map_apply {V U : C} (f : V ⟶ U)
    (α : (restrFun O U).obj F ⟶ (restrFun O U).obj G) :
    ((internalHom O F G).presheaf ⋙ CategoryTheory.forget _).map f.op α =
      homRestr O F G f α := rfl

/-- Let the objects `Y i` cover the site. A compatible family of morphisms `F|_{Y i} ⟶ G|_{Y i}` is
the restriction of a unique morphism `F ⟶ G`, if the internal Hom is a sheaf. -/
public theorem existsUnique_hom_of_isCompatible {J : GrothendieckTopology C}
    {I : Type w} {Y : I → C} (hY : J.CoversTop Y)
    (hs : Presheaf.IsSheaf J ((internalHom O F G).presheaf ⋙ CategoryTheory.forget _))
    {α : Presheaf.FamilyOfElementsOnObjects
      ((internalHom O F G).presheaf ⋙ CategoryTheory.forget _) Y}
    (hα : α.IsCompatible) :
    ∃! φ : F ⟶ G, ∀ i, (restrFun O (Y i)).map φ = α i := by
  obtain ⟨t, ht, hu⟩ := hα.existsUnique_section hY hs
  refine ⟨homOfSections O F G t, fun i => ?_, fun φ hφ => ?_⟩
  · exact (congrFun (congrArg Subtype.val (sectionsOfHom_homOfSections O F G t))
      (op (Y i))).trans (ht i)
  · have h : sectionsOfHom O F G φ = t := hu _ (fun i => hφ i)
    exact (homOfSections_sectionsOfHom O F G φ).symm.trans (congrArg (homOfSections O F G) h)

end
