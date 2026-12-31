/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MulSecFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.SectionTensorFormula.Scheme
public import Preliminaries.SheavesOfModules.TensorSheafSpellingIso.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MonoidalUnitBridge
public import SchemeTheory.PropertiesOfSchemes.TensorSectionNonvanishing.Basic

/-!
# Multiplication by a global section as a product of sections

## Main definitions

* `DCAG.SectionProduct.monoidalUnitSection`: the section `1` of the monoidal unit over an open.

## Main results

* `DCAG.SectionTensorFormula.toTensorSection_comp_whiskerLeft_val`: the morphism
  `F.val ⊗ G.val ⟶ (F ⊗ G).val` is natural in `G`.
* `DCAG.SectionTensorFormula.toTensorSection_unit_comp_rightUnitor_val`: its composite with the
  right unitor of sheaves, for the monoidal unit, is the right unitor of presheaves.
* `DCAG.SectionTensorFormula.mulRight_val_eq`: a formula for the morphism of presheaves of
  multiplication by a global section.
* `DCAG.SectionProduct.mulSec_eq_tensorSection`: multiplication of a section of `F` by a global
  section `f` of `G` is its product with the restriction of `f`.

## Implementation notes

`rw` does not identify the two forms of the sheafified tensor product and of the counit of
sheafification; the proofs are therefore terms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules (sheafifyValIso)
open scoped TensorProduct

universe w v u

namespace DCAG.SectionTensorFormula

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The counit of sheafification is natural. -/
theorem sheafifyCounit_naturality {G H : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)} (g : G ⟶ H) :
    (sheafify 𝒪 h𝒪).map g.val ≫ (sheafifyValIso 𝒪 h𝒪 H).hom = (sheafifyValIso 𝒪 h𝒪 G).hom ≫ g :=
  (DCAG.SheafInternalHom.sheafifyCounitIso 𝒪 h𝒪).hom.naturality g

/-- The unit of sheafification at a sheaf, followed by the counit, is the identity. -/
theorem toSheafify_comp_sheafifyCounit_val (F : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    toSheafify 𝒪 h𝒪 F.val ≫ (sheafifyValIso 𝒪 h𝒪 F).hom.val = 𝟙 F.val :=
  (sheafifyAdjunction 𝒪 h𝒪).right_triangle_components F

/-- The sheafification of the unit at a presheaf, followed by the counit, is the identity. -/
theorem map_toSheafify_comp_sheafifyCounit
    (P : PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj) :
    (sheafify 𝒪 h𝒪).map (toSheafify 𝒪 h𝒪 P) ≫
        (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom = 𝟙 ((sheafify 𝒪 h𝒪).obj P) :=
  (sheafifyAdjunction 𝒪 h𝒪).left_triangle_components P

/-- The morphism `(P ⊗ 𝟙_)^# ⟶ P^# ⊗ 𝟙_` of the monoidal structure of sheafification, followed by
the right unitor, is the sheafification of the right unitor. -/
theorem δ_comp_rightUnitor_hom (P : PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj) :
    Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) P
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
        (ρ_ ((sheafify 𝒪 h𝒪).obj P)).hom = (sheafify 𝒪 h𝒪).map (ρ_ P).hom :=
  calc Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) P
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
        (ρ_ ((sheafify 𝒪 h𝒪).obj P)).hom
      = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) P
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
          𝟙 ((sheafify 𝒪 h𝒪).obj P ⊗
              𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))) ≫
            (ρ_ ((sheafify 𝒪 h𝒪).obj P)).hom :=
        (whisker_eq _ (Category.id_comp (ρ_ ((sheafify 𝒪 h𝒪).obj P)).hom)).symm
    _ = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) P
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
          ((sheafify 𝒪 h𝒪).obj P ◁ Functor.OplaxMonoidal.η (sheafify 𝒪 h𝒪)) ≫
            (ρ_ ((sheafify 𝒪 h𝒪).obj P)).hom :=
        whisker_eq _ (eq_whisker (MonoidalCategory.whiskerLeft_id
          ((sheafify 𝒪 h𝒪).obj P) (𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)))).symm
            (ρ_ ((sheafify 𝒪 h𝒪).obj P)).hom)
    _ = (sheafify 𝒪 h𝒪).map (ρ_ P).hom :=
        Functor.OplaxMonoidal.right_unitality_hom (sheafify 𝒪 h𝒪) P

/-- The unit of sheafification is natural. -/
private theorem toSheafify_comp_map_val {P Q : PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj}
    (g : P ⟶ Q) :
    toSheafify 𝒪 h𝒪 P ≫ ((sheafify 𝒪 h𝒪).map g).val = g ≫ toSheafify 𝒪 h𝒪 Q :=
  ((sheafifyAdjunction 𝒪 h𝒪).unit.naturality g).symm

section Right

variable (F : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  {G H : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)}

/-- The isomorphism `sheafifyIsoTensorObj` is natural in its second variable. -/
theorem sheafifyIsoTensorObj_hom_whiskerLeft (g : G ⟶ H) :
    (sheafifyIsoTensorObj 𝒪 h𝒪 F G).hom ≫ F ◁ g =
      (sheafify 𝒪 h𝒪).map (F.val ◁ g.val) ≫
        (sheafifyIsoTensorObj 𝒪 h𝒪 F H).hom := by
  have hmid : ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) ≫ F ◁ g =
      ((sheafify 𝒪 h𝒪).obj F.val ◁ (sheafify 𝒪 h𝒪).map g.val) ≫
        ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 H).hom) := by
    rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, sheafifyCounit_naturality]
  exact calc Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val ≫
          ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) ≫ F ◁ g
      = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val ≫
          ((sheafify 𝒪 h𝒪).obj F.val ◁ (sheafify 𝒪 h𝒪).map g.val) ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 H).hom) :=
        whisker_eq (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val) hmid
    _ = (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val ≫
          ((sheafify 𝒪 h𝒪).obj F.val ◁ (sheafify 𝒪 h𝒪).map g.val)) ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 H).hom) :=
        (Category.assoc _ _ _).symm
    _ = ((sheafify 𝒪 h𝒪).map (F.val ◁ g.val) ≫
          Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val H.val) ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 H).hom) :=
        eq_whisker (Functor.OplaxMonoidal.δ_natural_right (sheafify 𝒪 h𝒪) F.val g.val)
          ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 H).hom)
    _ = (sheafify 𝒪 h𝒪).map (F.val ◁ g.val) ≫
          Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val H.val ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 H).hom) := Category.assoc _ _ _

/-- The morphism `F.val ⊗ G.val ⟶ (F ⊗ G).val` is natural in `G`. -/
theorem toTensorSection_comp_whiskerLeft_val (g : G ⟶ H) :
    toTensorSection 𝒪 h𝒪 F G ≫ (F ◁ g).val =
      (F.val ◁ g.val) ≫ toTensorSection 𝒪 h𝒪 F H :=
  have hstep : (sheafifyIsoTensorObj 𝒪 h𝒪 F G).hom.val ≫ (F ◁ g).val =
      ((sheafify 𝒪 h𝒪).map (F.val ◁ g.val)).val ≫
        (sheafifyIsoTensorObj 𝒪 h𝒪 F H).hom.val :=
    congrArg SheafOfModules.Hom.val (sheafifyIsoTensorObj_hom_whiskerLeft 𝒪 h𝒪 F g)
  (whisker_eq (toSheafify 𝒪 h𝒪 (F.val ⊗ G.val)) hstep).trans
    (eq_whisker (toSheafify_comp_map_val 𝒪 h𝒪 (F.val ◁ g.val))
      (sheafifyIsoTensorObj 𝒪 h𝒪 F H).hom.val)

end Right

section Sheafify

variable (F : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  (P : PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)

/-- The isomorphism `sheafifyIsoTensorObj` for a sheafification `P^#`, after the unit of `P`, is the
tensorator of sheafification followed by the counit of `F`. -/
theorem map_whiskerLeft_toSheafify_comp_sheafifyIsoTensorObj_hom :
    (sheafify 𝒪 h𝒪).map (F.val ◁ toSheafify 𝒪 h𝒪 P) ≫
        (sheafifyIsoTensorObj 𝒪 h𝒪 F ((sheafify 𝒪 h𝒪).obj P)).hom =
      Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P ≫
        ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj P) :=
  have hmid : ((sheafify 𝒪 h𝒪).obj F.val ◁ (sheafify 𝒪 h𝒪).map (toSheafify 𝒪 h𝒪 P)) ≫
      ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom) =
      (sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj P :=
    (whiskerLeft_comp_tensorHom _ _ _).trans
      ((congrArg ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ ·)
        (map_toSheafify_comp_sheafifyCounit 𝒪 h𝒪 P)).trans (tensorHom_id _ _))
  calc (sheafify 𝒪 h𝒪).map (F.val ◁ toSheafify 𝒪 h𝒪 P) ≫
          Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val ((sheafify 𝒪 h𝒪).obj P).val ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom)
      = ((sheafify 𝒪 h𝒪).map (F.val ◁ toSheafify 𝒪 h𝒪 P) ≫
          Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val ((sheafify 𝒪 h𝒪).obj P).val) ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom) :=
        (Category.assoc _ _ _).symm
    _ = (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P ≫
          ((sheafify 𝒪 h𝒪).obj F.val ◁ (sheafify 𝒪 h𝒪).map (toSheafify 𝒪 h𝒪 P))) ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom) :=
        eq_whisker (Functor.OplaxMonoidal.δ_natural_right (sheafify 𝒪 h𝒪) F.val
            (toSheafify 𝒪 h𝒪 P)).symm
          ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom)
    _ = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P ≫
          ((sheafify 𝒪 h𝒪).obj F.val ◁ (sheafify 𝒪 h𝒪).map (toSheafify 𝒪 h𝒪 P)) ≫
            ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 ((sheafify 𝒪 h𝒪).obj P)).hom) :=
        Category.assoc _ _ _
    _ = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P ≫
          ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj P) :=
        whisker_eq (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P) hmid

/-- The morphism `F.val ⊗ (P^#).val ⟶ (F ⊗ P^#).val`, after the unit of `P`, is the unit of
`F.val ⊗ P` followed by the tensorator of sheafification and the counit of `F`. -/
theorem toTensorSection_whiskerLeft_toSheafify :
    (F.val ◁ toSheafify 𝒪 h𝒪 P) ≫ toTensorSection 𝒪 h𝒪 F ((sheafify 𝒪 h𝒪).obj P) =
      toSheafify 𝒪 h𝒪 (F.val ⊗ P) ≫
        (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P ≫
          ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj P)).val :=
  have hstep : ((sheafify 𝒪 h𝒪).map (F.val ◁ toSheafify 𝒪 h𝒪 P)).val ≫
        (sheafifyIsoTensorObj 𝒪 h𝒪 F ((sheafify 𝒪 h𝒪).obj P)).hom.val =
      (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val P ≫
        ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj P)).val :=
    (SheafOfModules.comp_val _ _).symm.trans
      (congrArg SheafOfModules.Hom.val
        (map_whiskerLeft_toSheafify_comp_sheafifyIsoTensorObj_hom 𝒪 h𝒪 F P))
  (eq_whisker (toSheafify_comp_map_val 𝒪 h𝒪 (F.val ◁ toSheafify 𝒪 h𝒪 P)).symm
      (sheafifyIsoTensorObj 𝒪 h𝒪 F ((sheafify 𝒪 h𝒪).obj P)).hom.val).trans
    (whisker_eq (toSheafify 𝒪 h𝒪 (F.val ⊗ P)) hstep)

end Sheafify

section Unit

variable (F : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

/-- The tensorator of sheafification at the monoidal unit, followed by the counit of `F` and the
right unitor, is the sheafification of the right unitor followed by the counit. -/
theorem δ_comp_whiskerRight_counit_comp_rightUnitor :
    (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
        ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)))) ≫ (ρ_ F).hom =
      (sheafify 𝒪 h𝒪).map (ρ_ F.val).hom ≫ (sheafifyValIso 𝒪 h𝒪 F).hom :=
  calc (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
          ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)))) ≫ (ρ_ F).hom
      = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
          ((sheafifyValIso 𝒪 h𝒪 F).hom ▷ (sheafify 𝒪 h𝒪).obj
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) ≫ (ρ_ F).hom :=
        Category.assoc _ _ _
    _ = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
          (ρ_ ((sheafify 𝒪 h𝒪).obj F.val)).hom ≫ (sheafifyValIso 𝒪 h𝒪 F).hom :=
        whisker_eq _ (MonoidalCategory.rightUnitor_naturality ((sheafifyValIso 𝒪 h𝒪 F).hom))
    _ = (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫
          (ρ_ ((sheafify 𝒪 h𝒪).obj F.val)).hom) ≫ (sheafifyValIso 𝒪 h𝒪 F).hom :=
        (Category.assoc _ _ _).symm
    _ = (sheafify 𝒪 h𝒪).map (ρ_ F.val).hom ≫ (sheafifyValIso 𝒪 h𝒪 F).hom :=
        eq_whisker (δ_comp_rightUnitor_hom 𝒪 h𝒪 F.val) ((sheafifyValIso 𝒪 h𝒪 F).hom)

/-- The morphism `F.val ⊗ (𝟙_).val ⟶ (F ⊗ 𝟙_).val`, after the unit of sheafification and followed by
the right unitor of sheaves, is the right unitor of presheaves. -/
theorem toTensorSection_unit_comp_rightUnitor_val :
    (F.val ◁ toSheafify 𝒪 h𝒪 (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) ≫
        toTensorSection 𝒪 h𝒪 F (𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))) ≫
          (ρ_ F).hom.val = (ρ_ F.val).hom :=
  (eq_whisker (toTensorSection_whiskerLeft_toSheafify 𝒪 h𝒪 F
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) (ρ_ F).hom.val).trans
    ((whisker_eq (toSheafify 𝒪 h𝒪
          (F.val ⊗ 𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)))
        (congrArg SheafOfModules.Hom.val
          (δ_comp_whiskerRight_counit_comp_rightUnitor 𝒪 h𝒪 F))).trans
      ((eq_whisker (toSheafify_comp_map_val 𝒪 h𝒪 (ρ_ F.val).hom)
          (sheafifyValIso 𝒪 h𝒪 F).hom.val).trans
        ((whisker_eq (ρ_ F.val).hom (toSheafify_comp_sheafifyCounit_val 𝒪 h𝒪 F)).trans
          (Category.comp_id (ρ_ F.val).hom))))

end Unit

section MulRight

variable (F : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

/-- The inverse right unitor of a sheaf is that of its presheaf, followed by the unit of
sheafification and `toTensorSection`. -/
theorem rightUnitor_inv_val_eq :
    (ρ_ F).inv.val =
      (ρ_ F.val).inv ≫
        (F.val ◁ toSheafify 𝒪 h𝒪 (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) ≫
          toTensorSection 𝒪 h𝒪 F (𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))) :=
  have h1 : (ρ_ F.val).inv ≫
      (F.val ◁ toSheafify 𝒪 h𝒪 (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) ≫
        toTensorSection 𝒪 h𝒪 F (𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))) ≫
          (ρ_ F).hom.val = 𝟙 F.val :=
    (whisker_eq (ρ_ F.val).inv
      (toTensorSection_unit_comp_rightUnitor_val 𝒪 h𝒪 F)).trans (ρ_ F.val).inv_hom_id
  have hinv : (ρ_ F).hom.val ≫ (ρ_ F).inv.val =
      𝟙 (F ⊗ 𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))).val :=
    congrArg SheafOfModules.Hom.val (ρ_ F).hom_inv_id
  (((Category.comp_id _).symm.trans (whisker_eq _ hinv.symm)).trans
    ((eq_whisker h1 (ρ_ F).inv.val).trans (Category.id_comp (ρ_ F).inv.val))).symm

/-- Multiplication by a morphism `f` from the monoidal unit is, on presheaves, the inverse right
unitor, followed by the tensor product with `f` and `toTensorSection`. -/
theorem mulRight_val_eq {G : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)}
    (f : 𝟙_ (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) ⟶ G) :
    ((ρ_ F).inv ≫ F ◁ f).val =
      (ρ_ F.val).inv ≫
        (F.val ◁ (toSheafify 𝒪 h𝒪
            (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫ f.val)) ≫
          toTensorSection 𝒪 h𝒪 F G :=
  have hlast : (F.val ◁ toSheafify 𝒪 h𝒪
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) ≫
        (F.val ◁ f.val) ≫ toTensorSection 𝒪 h𝒪 F G =
      (F.val ◁ (toSheafify 𝒪 h𝒪
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)) ≫ f.val)) ≫
        toTensorSection 𝒪 h𝒪 F G :=
    eq_whisker (MonoidalCategory.whiskerLeft_comp F.val
      (toSheafify 𝒪 h𝒪 (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj))) f.val).symm
        (toTensorSection 𝒪 h𝒪 F G)
  (eq_whisker (rightUnitor_inv_val_eq 𝒪 h𝒪 F) (F ◁ f).val).trans
    (whisker_eq (ρ_ F.val).inv
      ((whisker_eq (F.val ◁ toSheafify 𝒪 h𝒪
          (𝟙_ (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj)))
        (toTensorSection_comp_whiskerLeft_val 𝒪 h𝒪 F f)).trans hlast))

end MulRight

end DCAG.SectionTensorFormula

namespace DCAG.SectionProduct

open DCAG.SectionTensorFormula

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-- The section `1` of the monoidal unit over an open. -/
def monoidalUnitSection (X : Scheme.{u}) (U : X.Opens) : Γ(𝟙_ X.Modules, U) :=
  (toSheafify X.presheaf (Scheme.ringCatIsSheaf X)
    (𝟙_ (PresheafOfModules.{u}
      (structureSheaf X.presheaf (Scheme.ringCatIsSheaf X)).obj))).app (op U) (1 : Γ(X, U))

/-- The product of a section `m` of `F` over `U` with a global section `f` of `G` is the product of
`m` and the section of `G` over `U` given by `f`. -/
theorem mulSec_eq_tensorSection (F G : X.Modules) (f : 𝟙_ X.Modules ⟶ G) {U : X.Opens}
    (m : Γ(F, U)) :
    DCAG.TensorSectionNonvanishing.mulSec F f m =
      tensorSection F G m (f.app U (monoidalUnitSection X U)) :=
  have hval : DCAG.TensorSectionNonvanishing.mulSec F f m =
      (toTensorSection X.presheaf (Scheme.ringCatIsSheaf X) F G).app (op U)
        (((forgetFun X).obj F ◁ (toSheafify X.presheaf (Scheme.ringCatIsSheaf X)
          (𝟙_ (PresheafOfModules.{u}
            (structureSheaf X.presheaf (Scheme.ringCatIsSheaf X)).obj)) ≫ f.val)).app (op U)
          ((ρ_ ((forgetFun X).obj F)).inv.app (op U) m)) :=
    congrArg
      (fun α : (forgetFun X).obj F ⟶ (forgetFun X).obj (F ⊗ G) ↦ α.app (op U) m)
      (mulRight_val_eq X.presheaf (Scheme.ringCatIsSheaf X) F f)
  have hrho : (ρ_ ((forgetFun X).obj F)).inv.app (op U) m =
      (m ⊗ₜ[Γ(X, U)] (1 : Γ(X, U)) : TensorProduct Γ(X, U) Γ(F, U) Γ(X, U)) :=
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply (R := Γ(X, U)) m
  hval.trans (congrArg
    (fun t : TensorProduct Γ(X, U) Γ(F, U) Γ(X, U) ↦
      (toTensorSection X.presheaf (Scheme.ringCatIsSheaf X) F G).app (op U)
        (((forgetFun X).obj F ◁ (toSheafify X.presheaf (Scheme.ringCatIsSheaf X)
          (𝟙_ (PresheafOfModules.{u}
            (structureSheaf X.presheaf (Scheme.ringCatIsSheaf X)).obj)) ≫ f.val)).app (op U) t))
    hrho)

end DCAG.SectionProduct
