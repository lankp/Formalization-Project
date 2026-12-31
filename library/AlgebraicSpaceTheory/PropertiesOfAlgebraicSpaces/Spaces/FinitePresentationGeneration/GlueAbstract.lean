/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/GlueAbstract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Glueing objects along restriction functors with left adjoints

Let `r_U : C_W ⥤ C_U`, `r_V : C_W ⥤ C_V`, `r_1 : C_U ⥤ C_P`, `r_2 : C_V ⥤ C_P` and `r_P : C_W ⥤ C_P`
be functors with isomorphisms `r_U ⋙ r_1 ≅ r_P ≅ r_V ⋙ r_2`, and let `L_U`, `L_V`, `L_2` be left
adjoint to `r_U`, `r_V`, `r_2`. Objects `G_U` of `C_U` and `H` of `C_V` with an isomorphism `θ : r_2
H ≅ r_1 G_U` have a glued object `G`, the pushout of `L_U G_U ⟵ L_V L_2 r_2 H ⟶ L_V H`.

## Main definitions

* `CategoryTheory.GlueSquare.glueObj`: the glued object.
* `CategoryTheory.GlueSquare.glueαU`, `CategoryTheory.GlueSquare.glueαV`: the comparisons
  `G_U ⟶ r_U G` and `H ⟶ r_V G`.
* `CategoryTheory.GlueSquare.glueDesc`: the morphism `G ⟶ F` given by compatible morphisms
  `G_U ⟶ r_U F` and `H ⟶ r_V F`.

## Main results

* `CategoryTheory.GlueSquare.r₂_map_glueαV`: the comparisons agree over `C_P`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe vW vU vV vP uW uU uV uP

namespace CategoryTheory.GlueSquare

variable {CW : Type uW} [Category.{vW} CW] {CU : Type uU} [Category.{vU} CU]
  {CV : Type uV} [Category.{vV} CV] {CP : Type uP} [Category.{vP} CP]
  (rU : CW ⥤ CU) (rV : CW ⥤ CV) (r₁ : CU ⥤ CP) (r₂ : CV ⥤ CP) (rP : CW ⥤ CP)
  (eU : rU ⋙ r₁ ≅ rP) (eV : rV ⋙ r₂ ≅ rP)
  {LU : CU ⥤ CW} {LV : CV ⥤ CW} {L₂ : CP ⥤ CV}
  (adjU : LU ⊣ rU) (adjV : LV ⊣ rV) (adj₂ : L₂ ⊣ r₂)
  (GU : CU) (H : CV) (θ : r₂.obj H ≅ r₁.obj GU)

/-- The composite `r_2 H ≅ r_1 G_U ⟶ r_1 r_U L_U G_U ≅ r_2 r_V L_U G_U` of `θ` and the unit of `L_U
⊣ r_U`. -/
def glueLeftAux : r₂.obj H ⟶ r₂.obj (rV.obj (LU.obj GU)) :=
  θ.hom ≫ r₁.map (adjU.unit.app GU) ≫ eU.hom.app (LU.obj GU) ≫ eV.inv.app (LU.obj GU)

/-- The morphism `L_V L_2 r_2 H ⟶ L_U G_U` that corresponds to `glueLeftAux` under the
adjunctions. -/
def glueLeft : LV.obj (L₂.obj (r₂.obj H)) ⟶ LU.obj GU :=
  (adjV.homEquiv _ _).symm
    ((adj₂.homEquiv _ _).symm (glueLeftAux rU rV r₁ r₂ rP eU eV adjU GU H θ))

/-- The morphism `L_V L_2 r_2 H ⟶ L_V H` given by the counit of `L_2 ⊣ r_2`. -/
def glueRight : LV.obj (L₂.obj (r₂.obj H)) ⟶ LV.obj H :=
  LV.map (adj₂.counit.app H)

/-- The morphism `r_2 H ⟶ r_2 r_V T` that corresponds to `L_V L_2 r_2 H ⟶ L_U G_U ⟶ T`. -/
theorem homEquiv_homEquiv_glueLeft_comp {T : CW} (g : LU.obj GU ⟶ T) :
    adj₂.homEquiv _ _
        (adjV.homEquiv _ _ (glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ ≫ g)) =
      θ.hom ≫ r₁.map (adjU.unit.app GU ≫ rU.map g) ≫ eU.hom.app T ≫ eV.inv.app T := by
  rw [glueLeft, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, glueLeftAux]
  simp only [Category.assoc, Functor.map_comp]
  have h₁ := eU.hom.naturality g
  have h₂ := eV.inv.naturality g
  simp only [Functor.comp_map] at h₁ h₂
  rw [← h₂, reassoc_of% h₁]

/-- The morphism `r_2 H ⟶ r_2 r_V T` that corresponds to `L_V L_2 r_2 H ⟶ L_V H ⟶ T`. -/
theorem homEquiv_homEquiv_glueRight_comp {T : CW} (g : LV.obj H ⟶ T) :
    adj₂.homEquiv _ _ (adjV.homEquiv _ _ (glueRight r₂ adj₂ H ≫ g)) =
      r₂.map (adjV.homEquiv _ _ g) := by
  rw [glueRight, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_unit adj₂, Adjunction.right_triangle_components, Category.id_comp]

variable [HasPushout (glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ)
  (glueRight r₂ adj₂ H)]

/-- The glued object, the pushout of `glueLeft` and `glueRight`. -/
abbrev glueObj : CW :=
  pushout (glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ) (glueRight r₂ adj₂ H)

/-- The comparison `G_U ⟶ r_U G` with the glued object. -/
def glueαU : GU ⟶ rU.obj (glueObj rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ) :=
  adjU.unit.app GU ≫ rU.map (pushout.inl (glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ)
    (glueRight r₂ adj₂ H))

/-- The comparison `H ⟶ r_V G` with the glued object. -/
def glueαV : H ⟶ rV.obj (glueObj rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ) :=
  adjV.unit.app H ≫ rV.map (pushout.inr (glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ)
    (glueRight r₂ adj₂ H))

/-- The comparison `H ⟶ r_V G` restricts to `θ` followed by the restriction of `G_U ⟶ r_U G`. -/
theorem r₂_map_glueαV :
    r₂.map (glueαV rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ) =
      θ.hom ≫ r₁.map (glueαU rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ) ≫
        eU.hom.app _ ≫ eV.inv.app _ := by
  have h := congrArg (fun k ↦ adj₂.homEquiv _ _ (adjV.homEquiv _ _ k))
    (pushout.condition (f := glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ)
      (g := glueRight r₂ adj₂ H))
  rw [homEquiv_homEquiv_glueLeft_comp, homEquiv_homEquiv_glueRight_comp,
    Adjunction.homEquiv_unit] at h
  rw [glueαV, glueαU, h]

section Desc

variable (F : CW) (ψU : GU ⟶ rU.obj F) (ψV : H ⟶ rV.obj F)
  (hθ : θ.hom ≫ r₁.map ψU ≫ eU.hom.app F = r₂.map ψV ≫ eV.hom.app F)

omit [HasPushout (glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ) (glueRight r₂ adj₂ H)] in
include hθ in
/-- Morphisms `G_U ⟶ r_U F` and `H ⟶ r_V F` compatible with `θ` give morphisms `L_U G_U ⟶ F` and
`L_V H ⟶ F` that agree on `L_V L_2 r_2 H`. -/
theorem glueLeft_comp_eq :
    glueLeft rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ ≫ (adjU.homEquiv _ _).symm ψU =
      glueRight r₂ adj₂ H ≫ (adjV.homEquiv _ _).symm ψV := by
  apply (adjV.homEquiv _ _).injective
  apply (adj₂.homEquiv _ _).injective
  rw [homEquiv_homEquiv_glueLeft_comp, homEquiv_homEquiv_glueRight_comp, Equiv.apply_symm_apply,
    ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply, reassoc_of% hθ, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- The morphism `G ⟶ F` from the glued object given by morphisms `G_U ⟶ r_U F` and `H ⟶ r_V F`
compatible with `θ`. -/
def glueDesc : glueObj rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ ⟶ F :=
  pushout.desc ((adjU.homEquiv _ _).symm ψU) ((adjV.homEquiv _ _).symm ψV)
    (glueLeft_comp_eq rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ F ψU ψV hθ)

/-- The composite of `G_U ⟶ r_U G` and the restriction of `glueDesc` is the given morphism `G_U ⟶
r_U F`. -/
theorem glueαU_comp_map_glueDesc :
    glueαU rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ ≫
        rU.map (glueDesc rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ F ψU ψV hθ) = ψU := by
  rw [glueαU, Category.assoc, ← Functor.map_comp, glueDesc, pushout.inl_desc,
    ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

/-- The composite of `H ⟶ r_V G` and the restriction of `glueDesc` is the given morphism `H ⟶ r_V
F`. -/
theorem glueαV_comp_map_glueDesc :
    glueαV rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ ≫
        rV.map (glueDesc rU rV r₁ r₂ rP eU eV adjU adjV adj₂ GU H θ F ψU ψV hθ) = ψV := by
  rw [glueαV, Category.assoc, ← Functor.map_comp, glueDesc, pushout.inr_desc,
    ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

end Desc

end CategoryTheory.GlueSquare

end
