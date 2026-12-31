/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction

/-!
# Glueing morphisms along a Mayer–Vietoris triangle

## Main definitions

* `CategoryTheory.mayerVietorisGlueMap`: the first map `sh_P(r_P F) ⟶ sh_U(r_U F)` of a
  Mayer–Vietoris triangle.
* `AlgebraicGeometry.Space.edsRestrictOpen`, `AlgebraicGeometry.Space.edsRestrictEtale`,
  `AlgebraicGeometry.Space.edsRestrictInter`, `AlgebraicGeometry.Space.edsRestrictFst`,
  `AlgebraicGeometry.Space.edsRestrictSnd`: the restrictions of modules of an elementary
  distinguished square.
* `AlgebraicGeometry.Space.edsRestrictCompOpen`, `AlgebraicGeometry.Space.edsRestrictCompEtale`,
  `AlgebraicGeometry.Space.edsDerivedRestrictCompOpen`,
  `AlgebraicGeometry.Space.edsDerivedRestrictCompEtale`: the iterated restrictions to `U ×_X V`, on
  modules and on derived categories.

## Main results

* `CategoryTheory.exists_hom_of_restrictionPair`: glueing of morphisms in a pretriangulated
  category.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08HB](https://stacks.math.columbia.edu/tag/08HB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

namespace CategoryTheory

section GlueMap

variable {DX : Type u₁} [Category.{v₁} DX] {DU : Type u₂} [Category.{v₂} DU]
  {DP : Type u₄} [Category.{v₄} DP]
  {rU : DX ⥤ DU} {shU : DU ⥤ DX} {rP : DX ⥤ DP} {shP : DP ⥤ DX} {rUP : DU ⥤ DP}

/-- Let `sh ⊣ r`.  The transpose of the composite of the counit with `φ : F ⟶ E` is `r φ`. -/
theorem Adjunction.homEquiv_counit_comp (adj : shU ⊣ rU) {F E : DX} (φ : F ⟶ E) :
    adj.homEquiv _ _ (adj.counit.app F ≫ φ) = rU.map φ := by
  rw [adj.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    Adjunction.right_triangle_components, Category.id_comp]

/-- Let `sh_P ⊣ r_P` and `sh_U ⊣ r_U`, and let `cmp : r_U ⋙ r_{UP} ≅ r_P`.  The morphism
`sh_P(r_P F) ⟶ sh_U(r_U F)` whose transpose `r_P F ⟶ r_P (sh_U (r_U F))` is `r_{UP}` of the unit of
`sh_U ⊣ r_U`. -/
def mayerVietorisGlueMap (adjP : shP ⊣ rP) (adjU : shU ⊣ rU) (cmp : rU ⋙ rUP ≅ rP) (F : DX) :
    shP.obj (rP.obj F) ⟶ shU.obj (rU.obj F) :=
  (adjP.homEquiv _ _).symm
    (cmp.inv.app F ≫ rUP.map (adjU.unit.app (rU.obj F)) ≫ cmp.hom.app (shU.obj (rU.obj F)))

/-- Let `φ : r_U F ⟶ r_U E`.  The transpose of the composite of `mayerVietorisGlueMap` with the
transpose of `φ` is `r_{UP} φ`, as a morphism `r_P F ⟶ r_P E`. -/
theorem homEquiv_mayerVietorisGlueMap_comp (adjP : shP ⊣ rP) (adjU : shU ⊣ rU)
    (cmp : rU ⋙ rUP ≅ rP) {F E : DX} (φ : rU.obj F ⟶ rU.obj E) :
    adjP.homEquiv _ _ (mayerVietorisGlueMap adjP adjU cmp F ≫
        (adjU.homEquiv _ _).symm φ) =
      cmp.inv.app F ≫ rUP.map φ ≫ cmp.hom.app E := by
  have e1 : cmp.hom.app (shU.obj (rU.obj F)) ≫ rP.map (shU.map φ) =
      rUP.map (rU.map (shU.map φ)) ≫ cmp.hom.app (shU.obj (rU.obj E)) :=
    (cmp.hom.naturality (shU.map φ)).symm
  have e2 : cmp.hom.app (shU.obj (rU.obj E)) ≫ rP.map (adjU.counit.app E) =
      rUP.map (rU.map (adjU.counit.app E)) ≫ cmp.hom.app E :=
    (cmp.hom.naturality (adjU.counit.app E)).symm
  have e3 : adjU.unit.app (rU.obj F) ≫ rU.map (shU.map φ) =
      φ ≫ adjU.unit.app (rU.obj E) := by
    have h := adjU.unit.naturality φ
    simp only [Functor.id_map, Functor.comp_map] at h
    exact h.symm
  have e4 : adjU.unit.app (rU.obj E) ≫ rU.map (adjU.counit.app E) = 𝟙 (rU.obj E) :=
    adjU.right_triangle_components E
  rw [Adjunction.homEquiv_counit, adjP.homEquiv_naturality_right, mayerVietorisGlueMap,
    Equiv.apply_symm_apply, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← Functor.map_comp_assoc, e3, Functor.map_comp_assoc, e2,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, e4,
    Category.comp_id]

/-- If the composite of the counit with `φ` is the transpose of `ψ`, then `r φ = ψ`. -/
private theorem map_eq_of_counit_comp_eq (adj : shU ⊣ rU) {F E : DX} (φ : F ⟶ E)
    (ψ : rU.obj F ⟶ rU.obj E) (h : (adj.homEquiv _ _).symm ψ = adj.counit.app F ≫ φ) :
    rU.map φ = ψ := by
  simpa [Adjunction.homEquiv_counit_comp] using congrArg (adj.homEquiv _ _) h.symm

end GlueMap

section Glue

variable {DX : Type u₁} [Category.{v₁} DX] [Preadditive DX] [HasZeroObject DX]
  [HasShift DX ℤ] [∀ n : ℤ, (shiftFunctor DX n).Additive] [Pretriangulated DX]
  {DU : Type u₂} [Category.{v₂} DU] {DV : Type u₃} [Category.{v₃} DV]
  {DP : Type u₄} [Category.{v₄} DP]
  {rU : DX ⥤ DU} {shU : DU ⥤ DX} {rV : DX ⥤ DV} {shV : DV ⥤ DX}
  {rP : DX ⥤ DP} {shP : DP ⥤ DX} {rUP : DU ⥤ DP} {rVP : DV ⥤ DP}

/-- Let `sh_Y ⊣ r_Y` be adjunctions for `Y = U, V, P` with `r_U ⋙ r_{UP} ≅ r_P` and `r_V ⋙ r_{VP} ≅
r_P`, and let `sh_P(r_P F) ⟶ sh_U(r_U F) ⊕ sh_V(r_V F) ⟶ F ⟶ (sh_P(r_P F))[1]` be a distinguished
triangle whose first map is the difference of the maps `mayerVietorisGlueMap` and whose second is
the sum of the counits.  Then morphisms `r_U F ⟶ r_U E` and `r_V F ⟶ r_V E` that agree under
`r_{UP}` and `r_{VP}` come from a morphism `F ⟶ E`. -/
theorem exists_hom_of_restrictionPair (adjP : shP ⊣ rP) (adjU : shU ⊣ rU) (adjV : shV ⊣ rV)
    (cmpU : rU ⋙ rUP ≅ rP) (cmpV : rV ⋙ rVP ≅ rP) {F E : DX}
    [HasBinaryBiproduct (shU.obj (rU.obj F)) (shV.obj (rV.obj F))]
    (δ : F ⟶ (shP.obj (rP.obj F))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk
        (biprod.lift (mayerVietorisGlueMap adjP adjU cmpU F)
          (-(mayerVietorisGlueMap adjP adjV cmpV F)))
        (biprod.desc (adjU.counit.app F) (adjV.counit.app F)) δ ∈ distTriang DX)
    (φU : rU.obj F ⟶ rU.obj E) (φV : rV.obj F ⟶ rV.obj E)
    (hagree : cmpU.inv.app F ≫ rUP.map φU ≫ cmpU.hom.app E =
      cmpV.inv.app F ≫ rVP.map φV ≫ cmpV.hom.app E) :
    ∃ φ : F ⟶ E, rU.map φ = φU ∧ rV.map φ = φV := by
  have hzero : biprod.lift (mayerVietorisGlueMap adjP adjU cmpU F)
        (-(mayerVietorisGlueMap adjP adjV cmpV F)) ≫
      biprod.desc ((adjU.homEquiv _ _).symm φU) ((adjV.homEquiv _ _).symm φV) = 0 := by
    rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero]
    exact (adjP.homEquiv _ _).injective
      ((homEquiv_mayerVietorisGlueMap_comp adjP adjU cmpU φU).trans
        (hagree.trans (homEquiv_mayerVietorisGlueMap_comp adjP adjV cmpV φV).symm))
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₂ _ hT _ hzero
  exact ⟨φ, map_eq_of_counit_comp_eq adjU φ φU (by simpa using congrArg (biprod.inl ≫ ·) hφ),
    map_eq_of_counit_comp_eq adjV φ φV (by simpa using congrArg (biprod.inr ≫ ·) hφ)⟩

end Glue

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The étale restrictions of modules along equal morphisms are isomorphic. -/
def etaleModulePullbackCongr {X Y : AlgebraicSpaces B S hS} {f g : X ⟶ Y}
    (hf : IsEtale B S hS f.hom) (hg : IsEtale B S hS g.hom) (h : f = g) :
    etaleModulePullback.{u, u} B S hS f hf ≅ etaleModulePullback.{u, u} B S hS g hg := by
  subst h
  exact Iso.refl _

section Square

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The restriction of modules from `X` to the open subspace `U` of an elementary distinguished
square. -/
abbrev edsRestrictOpen :=
  etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)

/-- The restriction of modules from `X` to the étale space `V` of an elementary distinguished
square. -/
abbrev edsRestrictEtale :=
  etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)

/-- The restriction of modules from `X` to `U ×_X V` for an elementary distinguished square. -/
abbrev edsRestrictInter :=
  etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)

/-- The restriction of modules from `U` to `U ×_X V` for an elementary distinguished square. -/
abbrev edsRestrictFst :=
  etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq)

/-- The restriction of modules from `V` to `U ×_X V` for an elementary distinguished square. -/
abbrev edsRestrictSnd :=
  etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)

/-- The restriction of modules to `U` and then to `U ×_X V` is the restriction to `U ×_X V`. -/
def edsRestrictCompOpen :
    edsRestrictOpen B S hS hsq ⋙ edsRestrictFst B S hS hsq ≅ edsRestrictInter B S hS hsq :=
  etaleModulePullbackComp B S hS (edsFst B S hS hsq) (edsOpenHom B S hS hsq)
    (isEtale_edsFst B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq)

/-- The restriction of modules to `V` and then to `U ×_X V` is the restriction to `U ×_X V`. -/
def edsRestrictCompEtale :
    edsRestrictEtale B S hS hsq ⋙ edsRestrictSnd B S hS hsq ≅ edsRestrictInter B S hS hsq :=
  etaleModulePullbackComp B S hS (edsSnd B S hS hsq) (edsEtaleHom B S hS hsq)
      (isEtale_edsSnd B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
      (isEtale_comp B S hS (isEtale_edsSnd B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)) ≪≫
    etaleModulePullbackCongr B S hS
      (isEtale_comp B S hS (isEtale_edsSnd B S hS hsq) (isEtale_edsEtaleHom B S hS hsq))
      (isEtale_edsInterHom B S hS hsq) (isPullback_edsInter B S hS hsq).w.symm

/-- On derived categories, the restriction to `U` and then to `U ×_X V` is the restriction to `U ×_X
V`. -/
def edsDerivedRestrictCompOpen :
    (edsRestrictOpen B S hS hsq).mapDerivedCategory ⋙
        (edsRestrictFst B S hS hsq).mapDerivedCategory ≅
      (edsRestrictInter B S hS hsq).mapDerivedCategory :=
  (Functor.mapDerivedCategoryComp (edsRestrictOpen B S hS hsq)
      (edsRestrictFst B S hS hsq)).symm ≪≫
    asIso (NatTrans.mapDerivedCategory (edsRestrictCompOpen B S hS hsq).hom)

/-- On derived categories, the restriction to `V` and then to `U ×_X V` is the restriction to `U ×_X
V`. -/
def edsDerivedRestrictCompEtale :
    (edsRestrictEtale B S hS hsq).mapDerivedCategory ⋙
        (edsRestrictSnd B S hS hsq).mapDerivedCategory ≅
      (edsRestrictInter B S hS hsq).mapDerivedCategory :=
  (Functor.mapDerivedCategoryComp (edsRestrictEtale B S hS hsq)
      (edsRestrictSnd B S hS hsq)).symm ≪≫
    asIso (NatTrans.mapDerivedCategory (edsRestrictCompEtale B S hS hsq).hom)

end Square

end AlgebraicGeometry.Space
