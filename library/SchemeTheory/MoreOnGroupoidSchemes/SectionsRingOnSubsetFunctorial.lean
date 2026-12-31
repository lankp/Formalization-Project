/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/SectionsRingOnSubsetFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.MoreOnGroupoidSchemes.FlatBaseChangeOnIntersection

/-!
# Functoriality of the ring of functions on a subset

## Main definitions

* `AlgebraicGeometry.Scheme.sectionsRingOnSubsetMap`: the homomorphism `Γ(E, 𝒪_Y) ⟶ Γ(E', 𝒪_X)` of a
  morphism `f : X ⟶ Y` with `f(E') ⊆ E`.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The map `E' ⟶ E` of a morphism `f : X ⟶ Y` with `f(E') ⊆ E`. -/
def subsetBaseMap {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ f.base ⁻¹' E) : TopCat.of E' ⟶ TopCat.of E :=
  TopCat.ofHom ⟨fun x ↦ ⟨f.base x.1, h x.2⟩, by fun_prop⟩

/-- The morphism of sheaves `𝒪_Y ⟶ f_* 𝒪_X`. -/
def schemeSheafHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.toSheafedSpace.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.toSheafedSpace.sheaf :=
  ObjectProperty.homMk f.c

/-- The morphism of sheaves `𝒪_Y ⟶ f_*(𝒪_X|_{E'})`. -/
def inverseImageAdjointHom {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ f.base ⁻¹' E) :
    Y.toSheafedSpace.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of Y) E)).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap f E E' h)).obj
          ((TopCat.Sheaf.pullback CommRingCat.{u}
            (DCAG.subsetInclusion (TopCat.of X) E')).obj X.toSheafedSpace.sheaf)) :=
  schemeSheafHom f ≫
    (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (DCAG.subsetInclusion (TopCat.of X) E')).unit.app X.toSheafedSpace.sheaf)

/-- The morphism of sheaves `𝒪_Y|_E ⟶ f_*(𝒪_X|_{E'})` on `E`. -/
def inverseImageSheafMap {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ f.base ⁻¹' E) :
    (TopCat.Sheaf.pullback CommRingCat.{u}
        (DCAG.subsetInclusion (TopCat.of Y) E)).obj Y.toSheafedSpace.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap f E E' h)).obj
        ((TopCat.Sheaf.pullback CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of X) E')).obj X.toSheafedSpace.sheaf) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (DCAG.subsetInclusion (TopCat.of Y) E)).homEquiv Y.toSheafedSpace.sheaf
        ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap f E E' h)).obj
          ((TopCat.Sheaf.pullback CommRingCat.{u}
            (DCAG.subsetInclusion (TopCat.of X) E')).obj X.toSheafedSpace.sheaf))).symm
    (inverseImageAdjointHom f E E' h)

/-- `inverseImageSheafMap` is adjoint to `inverseImageAdjointHom`. -/
lemma unit_comp_inverseImageSheafMap {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ f.base ⁻¹' E) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of Y) E)).unit.app Y.toSheafedSpace.sheaf ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of Y) E)).map (inverseImageSheafMap f E E' h) =
      inverseImageAdjointHom f E E' h :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (DCAG.subsetInclusion (TopCat.of Y) E)).homEquiv Y.toSheafedSpace.sheaf
        ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap f E E' h)).obj
          ((TopCat.Sheaf.pullback CommRingCat.{u}
            (DCAG.subsetInclusion (TopCat.of X) E')).obj
              X.toSheafedSpace.sheaf))).apply_symm_apply (inverseImageAdjointHom f E E' h)

/-- `inverseImageAdjointHom` of a composition. -/
lemma inverseImageAdjointHom_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (EZ : Set Z)
    (EY : Set Y) (EX : Set X) (h₁ : EY ⊆ g.base ⁻¹' EZ) (h₂ : EX ⊆ f.base ⁻¹' EY) :
    inverseImageAdjointHom g EZ EY h₁ ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u}
            (DCAG.subsetInclusion (TopCat.of Z) EZ)).map
          ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap g EZ EY h₁)).map
            (inverseImageSheafMap f EY EX h₂)) =
      inverseImageAdjointHom (f ≫ g) EZ EX (fun _ hx ↦ h₁ (h₂ hx)) :=
  congrArg (fun z ↦ schemeSheafHom g ≫ z)
    (congrArg (TopCat.Sheaf.pushforward CommRingCat.{u} g.base).map
      (unit_comp_inverseImageSheafMap f EY EX h₂))

/-- `inverseImageSheafMap` of a composition. -/
lemma inverseImageSheafMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (EZ : Set Z)
    (EY : Set Y) (EX : Set X) (h₁ : EY ⊆ g.base ⁻¹' EZ) (h₂ : EX ⊆ f.base ⁻¹' EY) :
    inverseImageSheafMap g EZ EY h₁ ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap g EZ EY h₁)).map
          (inverseImageSheafMap f EY EX h₂) =
      inverseImageSheafMap (f ≫ g) EZ EX (fun _ hx ↦ h₁ (h₂ hx)) :=
  (Adjunction.homEquiv_naturality_right_symm
        (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of Z) EZ))
        (inverseImageAdjointHom g EZ EY h₁)
        ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap g EZ EY h₁)).map
          (inverseImageSheafMap f EY EX h₂))).symm.trans
    (congrArg
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of Z) EZ)).homEquiv Z.toSheafedSpace.sheaf
            ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap g EZ EY h₁)).obj
              ((TopCat.Sheaf.pushforward CommRingCat.{u} (subsetBaseMap f EY EX h₂)).obj
                ((TopCat.Sheaf.pullback CommRingCat.{u}
                  (DCAG.subsetInclusion (TopCat.of X) EX)).obj
                    X.toSheafedSpace.sheaf)))).symm
      (inverseImageAdjointHom_comp f g EZ EY EX h₁ h₂))

/-- `inverseImageSheafMap` of the identity. -/
lemma inverseImageSheafMap_id {X : Scheme.{u}} (E : Set X)
    (h : E ⊆ (𝟙 X : X ⟶ X).base ⁻¹' E) :
    inverseImageSheafMap (𝟙 X) E E h = 𝟙 _ :=
  Adjunction.homEquiv_symm_unit
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (DCAG.subsetInclusion (TopCat.of X) E)) X.toSheafedSpace.sheaf

/-- The homomorphism `Γ(E, 𝒪_Y) ⟶ Γ(E', 𝒪_X)` of a morphism `f : X ⟶ Y` with `f(E') ⊆ E`. -/
def Scheme.sectionsRingOnSubsetMap {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Set Y) (E' : Set X)
    (h : E' ⊆ f.base ⁻¹' E) : Y.sectionsRingOnSubset E ⟶ X.sectionsRingOnSubset E' :=
  (inverseImageSheafMap f E E' h).hom.app (op ⊤)

/-- `sectionsRingOnSubsetMap` of equal morphisms. -/
lemma Scheme.sectionsRingOnSubsetMap_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (e : f = f')
    (E : Set Y) (E' : Set X) (h : E' ⊆ f.base ⁻¹' E) (h' : E' ⊆ f'.base ⁻¹' E) :
    Scheme.sectionsRingOnSubsetMap f E E' h = Scheme.sectionsRingOnSubsetMap f' E E' h' := by
  subst e
  rfl

/-- `sectionsRingOnSubsetMap` of the identity. -/
@[simp]
lemma Scheme.sectionsRingOnSubsetMap_id {X : Scheme.{u}} (E : Set X)
    (h : E ⊆ (𝟙 X : X ⟶ X).base ⁻¹' E) :
    Scheme.sectionsRingOnSubsetMap (𝟙 X) E E h = 𝟙 (X.sectionsRingOnSubset E) :=
  congrArg (fun z ↦ z.hom.app (op ⊤)) (inverseImageSheafMap_id E h)

/-- `sectionsRingOnSubsetMap` of a composition. -/
@[reassoc]
lemma Scheme.sectionsRingOnSubsetMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (EZ : Set Z) (EY : Set Y) (EX : Set X) (h₁ : EY ⊆ g.base ⁻¹' EZ)
    (h₂ : EX ⊆ f.base ⁻¹' EY) :
    Scheme.sectionsRingOnSubsetMap g EZ EY h₁ ≫ Scheme.sectionsRingOnSubsetMap f EY EX h₂ =
      Scheme.sectionsRingOnSubsetMap (f ≫ g) EZ EX (fun _ hx ↦ h₁ (h₂ hx)) :=
  congrArg (fun z ↦ z.hom.app (op ⊤)) (inverseImageSheafMap_comp f g EZ EY EX h₁ h₂)

/-- Restriction of global functions to `E` is the unit of the adjunction for the inverse image. -/
lemma Scheme.topToSubset_eq_unit_app (X : Scheme.{u}) (E : Set X) :
    X.topToSubset E =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (DCAG.subsetInclusion (TopCat.of X) E)).unit.app
          X.toSheafedSpace.sheaf).hom.app (op ⊤) := by
  have hid : ∀ i : (op ((Opens.map (DCAG.subsetInclusion (TopCat.of X) E)).obj ⊤) :
        (TopologicalSpace.Opens (TopCat.of E))ᵒᵖ) ⟶ op ⊤,
      ((TopCat.Sheaf.pullback CommRingCat.{u}
          (DCAG.subsetInclusion (TopCat.of X) E)).obj X.toSheafedSpace.sheaf).obj.map i
        = 𝟙 _ := by
    intro i
    rw [Subsingleton.elim i (𝟙 _)]
    exact CategoryTheory.Functor.map_id _ _
  rw [Scheme.topToSubset, hid]
  exact Category.comp_id _

/-- `sectionsRingOnSubsetMap` commutes with the restriction of global functions. -/
@[reassoc]
lemma Scheme.topToSubset_comp_sectionsRingOnSubsetMap {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Set Y)
    (E' : Set X) (h : E' ⊆ f.base ⁻¹' E) :
    Y.topToSubset E ≫ Scheme.sectionsRingOnSubsetMap f E E' h =
      f.appTop ≫ X.topToSubset E' := by
  rw [Y.topToSubset_eq_unit_app E, X.topToSubset_eq_unit_app E']
  exact congrArg (fun z ↦ z.hom.app (op ⊤)) (unit_comp_inverseImageSheafMap f E E' h)

/-- Composition of two commutative squares. -/
private lemma comp_assoc_of_naturality {C : Type*} [Category C] {A M N N' B D : C}
    {a : A ⟶ M} {pm : M ⟶ N} {t : N ⟶ B} {tA : M ⟶ N'} {qm : N' ⟶ B} {c : A ⟶ D}
    {b : D ⟶ N'} (hnat : pm ≫ t = tA ≫ qm) (key : a ≫ tA = c ≫ b) :
    (a ≫ pm) ≫ t = c ≫ b ≫ qm := by
  rw [Category.assoc, hnat, ← Category.assoc, key, Category.assoc]

/-- `sectionsRingOnSubsetMap` commutes with the restriction of functions from opens `U i ⊇ E`. -/
lemma Scheme.stageToSubset_comp_sectionsRingOnSubsetMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {I : Type u} (U : I → Y.Opens) (E : Set Y) (hE : ∀ i, E ⊆ U i) (E' : Set X)
    (h : E' ⊆ f.base ⁻¹' E) (i : intersectionIndex U) :
    Y.stageToSubset U E hE i ≫ Scheme.sectionsRingOnSubsetMap f E E' h =
      f.appLE (U i.val) (f ⁻¹ᵁ U i.val) le_rfl ≫
        X.stageToSubset (fun j ↦ f ⁻¹ᵁ U j) E' (fun j _ hx ↦ hE j (h hx)) ⟨i.val⟩ := by
  have hnat := (inverseImageSheafMap f E E' h).hom.naturality
    (homOfLE (show (⊤ : TopologicalSpace.Opens (TopCat.of E)) ≤
        (TopologicalSpace.Opens.map (DCAG.subsetInclusion (TopCat.of Y) E)).obj (U i.val) from
      fun x _ ↦ hE i.val x.2)).op
  have key :
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
            (DCAG.subsetInclusion (TopCat.of Y) E)).unit.app
          Y.toSheafedSpace.sheaf).hom.app (op (U i.val)) ≫
          (inverseImageSheafMap f E E' h).hom.app
            (op ((TopologicalSpace.Opens.map
              (DCAG.subsetInclusion (TopCat.of Y) E)).obj (U i.val))) =
        f.appLE (U i.val) (f ⁻¹ᵁ U i.val) le_rfl ≫
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
              (DCAG.subsetInclusion (TopCat.of X) E')).unit.app
            X.toSheafedSpace.sheaf).hom.app (op (f ⁻¹ᵁ U i.val)) := by
    rw [Scheme.Hom.appLE_eq_app]
    exact congrArg (fun z ↦ z.hom.app (op (U i.val))) (unit_comp_inverseImageSheafMap f E E' h)
  exact comp_assoc_of_naturality hnat key

end AlgebraicGeometry

end
