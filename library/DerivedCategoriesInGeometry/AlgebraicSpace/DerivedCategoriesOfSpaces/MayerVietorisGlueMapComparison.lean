/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisGlueMapComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExtRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueing
public import SchemeTheory.EtaleCohomology.WeightedTrace.WeightedTraceDerived

/-!
# The first map of the Mayer–Vietoris triangle and derived adjunctions

Let `R` and `Q` be composable functors with `e : R ⋙ Q ≅ T`, and let `L ⊣ T` and `L' ⊣ R`.  These
give a natural transformation `T ⋙ L ⟶ R ⋙ L'`, the first map of a Mayer–Vietoris triangle.  For
exact functors on abelian categories, its derived form is the one of the derived adjunctions.

## Main results

* `CategoryTheory.Adjunction.mapDerivedCategory_unit_eq`: the unit of the derived adjunction is the
  derived unit.
* `CategoryTheory.Functor.mapDerivedCategoryComp_assoc_inv`,
  `CategoryTheory.Functor.whiskerLeft_mapDerivedCategoryIdIso_hom`,
  `CategoryTheory.Functor.whiskerRight_mapDerivedCategoryIdIso_hom`: associativity and unit laws of
  the isomorphism between the derived functor of a composite and the composite of the derived
  functors.
* `CategoryTheory.Adjunction.mapDerivedCategory_factorLeftAdjointComparison`,
  `CategoryTheory.mapDerivedCategory_factorLeftAdjointComparison_app_eq_mayerVietorisGlueMap`
* `AlgebraicGeometry.Space.mapDerivedCategory_edsShriekOpenComparison_app`,
  `AlgebraicGeometry.Space.mapDerivedCategory_edsShriekEtaleComparison_app`: the case of an
  elementary distinguished square.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08HB](https://stacks.math.columbia.edu/tag/08HB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄

namespace CategoryTheory

attribute [local instance] HasDerivedCategory.standard

section Bridges

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The isomorphisms `mapDerivedCategoryComp` and `mapDerivedCategoryCompIso` between the derived
functor of a composite and the composite of the derived functors have the same inverse. -/
theorem Functor.mapDerivedCategoryComp_eq (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (Functor.mapDerivedCategoryComp F G).inv =
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [Functor.mapDerivedCategoryComp_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapHomologicalComplexCompIso_refl_hom_app]
  simp

end Bridges

section Coherence

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]
  {C₄ : Type u₄} [Category.{v₄} C₄] [Abelian C₄] [HasDerivedCategory.{w₄} C₄]

omit [HasDerivedCategory.{w₂} C₂] in
/-- For exact functors `X`, `Y` and `Z`, the isomorphisms that compute the derived functors of `Z`,
of `(X ⋙ Y) ⋙ Z` and of `X ⋙ Y ⋙ Z` on complexes do not depend on the bracketing. -/
private theorem mapDerivedCategoryFactors_hom_app_comp_inv_app (X : C₁ ⥤ C₂) (Y : C₂ ⥤ C₃)
    (Z : C₃ ⥤ C₄) [X.Additive] [PreservesFiniteLimits X] [PreservesFiniteColimits X]
    [Y.Additive] [PreservesFiniteLimits Y] [PreservesFiniteColimits Y]
    [Z.Additive] [PreservesFiniteLimits Z] [PreservesFiniteColimits Z] (K : CochainComplex C₁ ℤ) :
    Z.mapDerivedCategoryFactors.hom.app
          (((X ⋙ Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        ((X ⋙ Y) ⋙ Z).mapDerivedCategoryFactors.inv.app K =
      Z.mapDerivedCategoryFactors.hom.app ((Y.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((X.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (X ⋙ Y ⋙ Z).mapDerivedCategoryFactors.inv.app K :=
  rfl

/-- The isomorphism between the derived functor of a composite and the composite of the derived
functors is associative. -/
theorem Functor.mapDerivedCategoryComp_assoc_inv (X : C₁ ⥤ C₂) (Y : C₂ ⥤ C₃) (Z : C₃ ⥤ C₄)
    [X.Additive] [PreservesFiniteLimits X] [PreservesFiniteColimits X]
    [Y.Additive] [PreservesFiniteLimits Y] [PreservesFiniteColimits Y]
    [Z.Additive] [PreservesFiniteLimits Z] [PreservesFiniteColimits Z] :
    Functor.whiskerRight (Functor.mapDerivedCategoryComp X Y).inv Z.mapDerivedCategory ≫
        (Functor.mapDerivedCategoryComp (X ⋙ Y) Z).inv =
      Functor.whiskerLeft X.mapDerivedCategory (Functor.mapDerivedCategoryComp Y Z).inv ≫
        (Functor.mapDerivedCategoryComp X (Y ⋙ Z)).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun K ↦ ?_
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  have hnat := (Functor.mapDerivedCategoryComp Y Z).inv.naturality
    (X.mapDerivedCategoryFactors.hom.app K)
  dsimp only [Functor.comp_map] at hnat
  rw [Functor.mapDerivedCategoryComp_inv_app_Q, Functor.mapDerivedCategoryComp_inv_app_Q,
    Functor.mapDerivedCategoryComp_inv_app_Q, ← reassoc_of% hnat,
    Functor.mapDerivedCategoryComp_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapHomologicalComplexCompIso_refl_hom_app,
    DCAG.DerivedCategoryComparisons.mapHomologicalComplexCompIso_refl_hom_app,
    DCAG.DerivedCategoryComparisons.mapHomologicalComplexCompIso_refl_hom_app,
    DCAG.DerivedCategoryComparisons.mapHomologicalComplexCompIso_refl_hom_app]
  simp only [← CategoryTheory.Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app]
  simp [mapDerivedCategoryFactors_hom_app_comp_inv_app]

end Coherence

section Unit

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits R] [PreservesFiniteColimits R] in
/-- The unit of the adjunction on cochain complexes is the unit in each degree. -/
private theorem unit_mapHomologicalComplex_key (adj : L ⊣ R) (K : CochainComplex C ℤ) :
    (NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K =
      (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K ≫
        (adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (L ⋙ R))
          (ComplexShape.up ℤ)).hom.app K := by
  ext i
  simp [Adjunction.mapHomologicalComplex]

/-- The unit of the derived adjunction of exact functors is the derived unit. -/
theorem Adjunction.mapDerivedCategory_unit_eq (adj : L ⊣ R) :
    NatTrans.mapDerivedCategory adj.unit =
      (Functor.mapDerivedCategoryIdIso _).hom ≫ (Adjunction.mapDerivedCategory adj).unit ≫
        (Functor.mapDerivedCategoryComp L R).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun K ↦ ?_
  have hA : (Functor.mapDerivedCategoryIdIso _).hom.app (DerivedCategory.Q.obj K) =
      (𝟭 C).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K) :=
    Functor.mapDerivedCategoryIdIso_hom_app K
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    Functor.mapDerivedCategoryComp_inv_app_Q, hA, Adjunction.mapDerivedCategory,
    Adjunction.localization_unit_app, unit_mapHomologicalComplex_key adj K]
  simp only [CatCommSq.iso, Iso.symm_hom, Category.assoc, Functor.map_comp]
  simp

end Unit

section GlueMap

variable {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] (R : A ⥤ D) (Q : D ⥤ E) (T : A ⥤ E) (e : R ⋙ Q ≅ T) {L : E ⥤ A}
  {L' : D ⥤ A}

/-- The map `mayerVietorisGlueMap` is `factorLeftAdjointComparison` at an object. -/
theorem mayerVietorisGlueMap_eq_factorLeftAdjointComparison_app (adj : L ⊣ T) (adj' : L' ⊣ R)
    (F : A) :
    mayerVietorisGlueMap adj adj' e F =
      (Adjunction.factorLeftAdjointComparison R Q T e adj adj').app F := by
  apply (adj.homEquiv (T.obj F) ((R ⋙ L').obj F)).injective
  rw [Adjunction.homEquiv_factorLeftAdjointComparison_app, Adjunction.factorUnit_app,
    mayerVietorisGlueMap]
  exact Equiv.apply_symm_apply _ _

/-- The natural transformation `factorUnit` is the unit of `L' ⊣ R` between `R` and `Q`, composed
with `e : R ⋙ Q ≅ T`. -/
theorem Adjunction.factorUnit_eq (adj' : L' ⊣ R) :
    Adjunction.factorUnit R Q T e adj' =
      e.inv ≫ Functor.whiskerLeft R (Functor.whiskerRight adj'.unit Q) ≫
        Functor.whiskerLeft (R ⋙ L') e.hom := by
  ext F
  rw [Adjunction.factorUnit_app]
  simp

/-- The transpose of `factorLeftAdjointComparison` under `L ⊣ T` is `factorUnit`. -/
theorem Adjunction.whiskerLeft_unit_comp_whiskerRight_factorLeftAdjointComparison
    (adj : L ⊣ T) (adj' : L' ⊣ R) :
    Functor.whiskerLeft T adj.unit ≫
        Functor.whiskerRight (Adjunction.factorLeftAdjointComparison R Q T e adj adj') T =
      Adjunction.factorUnit R Q T e adj' := by
  ext F
  dsimp
  rw [← Adjunction.homEquiv_factorLeftAdjointComparison_app, Adjunction.homEquiv_unit]

end GlueMap

section DerivedComparison

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- The derived natural transformation of `e⁻¹` is the inverse of that of an isomorphism `e` of
exact functors. -/
theorem NatTrans.inv_mapDerivedCategory {F G : C₁ ⥤ C₂} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    inv (NatTrans.mapDerivedCategory e.hom) =
      NatTrans.mapDerivedCategory e.inv := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [← NatTrans.mapDerivedCategory_comp, e.hom_inv_id,
    NatTrans.mapDerivedCategory_id]

/-- The isomorphism between the derived functor of the identity and the identity, at a complex. -/
theorem Functor.mapDerivedCategoryIdIso_hom_app_Q_eq (P : CochainComplex C₁ ℤ) :
    (Functor.mapDerivedCategoryIdIso _).hom.app (DerivedCategory.Q.obj P) =
      (𝟭 C₁).mapDerivedCategoryFactors.hom.app P := by
  have hrefl : (Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℤ)).hom.app P = 𝟙 _ := by
    ext i
    simp
  have h := Functor.mapDerivedCategoryIdIso_hom_app P
  rw [hrefl] at h
  exact h.trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- The isomorphism between a composite on complexes and the composite of the functors on complexes
does not change `mapDerivedCategoryFactors`. -/
private theorem map_compIso_refl_comp_factors_inv {X Y Z : Type*} [Category X] [Abelian X]
    [HasDerivedCategory X] [Category Y] [Abelian Y] [Category Z] [Abelian Z]
    [HasDerivedCategory Z] (F : X ⥤ Y) (G : Y ⥤ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (K : CochainComplex X ℤ) :
    DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom.app K) ≫
      (F ⋙ G).mapDerivedCategoryFactors.inv.app K =
        (F ⋙ G).mapDerivedCategoryFactors.inv.app K := by
  rw [DCAG.DerivedCategoryComparisons.mapHomologicalComplexCompIso_refl_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The isomorphism `mapDerivedCategoryComp` for `F ⋙ 𝟭` is that of the derived functor of the
identity with the identity. -/
theorem Functor.whiskerLeft_mapDerivedCategoryIdIso_hom
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Functor.whiskerLeft F.mapDerivedCategory (Functor.mapDerivedCategoryIdIso _).hom =
      (Functor.mapDerivedCategoryComp F (𝟭 C₂)).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [Functor.mapDerivedCategoryComp_inv_app_Q]
  dsimp only [Functor.whiskerLeft_app]
  have htail : DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (F ⋙ 𝟭 C₂)) (ComplexShape.up ℤ)).hom.app K) ≫
      (F ⋙ 𝟭 C₂).mapDerivedCategoryFactors.inv.app K =
      F.mapDerivedCategoryFactors.inv.app K :=
    map_compIso_refl_comp_factors_inv F (𝟭 C₂) K
  have hfi : F.mapDerivedCategoryFactors.hom.app K ≫
      F.mapDerivedCategoryFactors.inv.app K = 𝟙 _ :=
    Iso.hom_inv_id_app F.mapDerivedCategoryFactors K
  have hnat := (Functor.mapDerivedCategoryIdIso _).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app K)
  dsimp only [Functor.id_map, Functor.comp_obj] at hnat
  rw [htail, ← Functor.mapDerivedCategoryIdIso_hom_app_Q_eq, reassoc_of% hnat, hfi]
  exact (Category.comp_id _).symm

/-- The isomorphism `mapDerivedCategoryComp` for `𝟭 ⋙ G` is that of the derived functor of the
identity with the identity. -/
theorem Functor.whiskerRight_mapDerivedCategoryIdIso_hom
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    Functor.whiskerRight (Functor.mapDerivedCategoryIdIso _).hom G.mapDerivedCategory =
      (Functor.mapDerivedCategoryComp (𝟭 C₁) G).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [Functor.mapDerivedCategoryComp_inv_app_Q]
  dsimp only [Functor.whiskerRight_app]
  have htail : DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (𝟭 C₁ ⋙ G)) (ComplexShape.up ℤ)).hom.app K) ≫
      (𝟭 C₁ ⋙ G).mapDerivedCategoryFactors.inv.app K =
      G.mapDerivedCategoryFactors.inv.app K :=
    map_compIso_refl_comp_factors_inv (𝟭 C₁) G K
  have hfi : G.mapDerivedCategoryFactors.hom.app
        (((𝟭 C₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      G.mapDerivedCategoryFactors.inv.app K = 𝟙 _ :=
    Iso.hom_inv_id_app G.mapDerivedCategoryFactors K
  rw [htail, hfi, Functor.mapDerivedCategoryIdIso_hom_app_Q_eq]
  exact (Category.comp_id _).symm

/-- The derived form of a natural transformation of exact functors commutes with composition on the
right. -/
theorem NatTrans.mapDerivedCategoryComp_whiskerRight (F G : C₁ ⥤ C₂) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : F ⟶ G) (H : C₂ ⥤ C₃)
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (Functor.mapDerivedCategoryComp F H).inv ≫
        NatTrans.mapDerivedCategory (Functor.whiskerRight η H) =
      Functor.whiskerRight (NatTrans.mapDerivedCategory η) H.mapDerivedCategory ≫
        (Functor.mapDerivedCategoryComp G H).inv := by
  rw [Functor.mapDerivedCategoryComp_eq, Functor.mapDerivedCategoryComp_eq]
  exact NatTrans.mapDerivedCategory_whiskerRight F G η H

/-- The derived form of a natural transformation of exact functors commutes with composition on the
left. -/
theorem NatTrans.mapDerivedCategoryComp_whiskerLeft (H : C₁ ⥤ C₂) [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (F G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : F ⟶ G) :
    (Functor.mapDerivedCategoryComp H F).inv ≫
        NatTrans.mapDerivedCategory (Functor.whiskerLeft H η) =
      Functor.whiskerLeft H.mapDerivedCategory (NatTrans.mapDerivedCategory η) ≫
        (Functor.mapDerivedCategoryComp H G).inv := by
  rw [Functor.mapDerivedCategoryComp_eq, Functor.mapDerivedCategoryComp_eq]
  exact NatTrans.mapDerivedCategory_whiskerLeft H F G η

end DerivedComparison
section DerivedFactorComparison

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  (R : A ⥤ D) (Q : D ⥤ E) (T : A ⥤ E) [R.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteColimits R] [Q.Additive] [PreservesFiniteLimits Q]
  [PreservesFiniteColimits Q] [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] (e : R ⋙ Q ≅ T) {L : E ⥤ A} {L' : D ⥤ A}
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']

omit [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L'.Additive] [PreservesFiniteLimits L']
  [PreservesFiniteColimits L'] in
/-- The derived natural transformation of `F(α)`, for an exact functor `F`, in terms of that of `α`.
-/
private theorem mapDerivedCategory_whiskerLeft {G G' : D ⥤ E} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [G'.Additive] [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (α : G ⟶ G') :
    NatTrans.mapDerivedCategory (Functor.whiskerLeft R α) =
      (Functor.mapDerivedCategoryComp R G).hom ≫
        Functor.whiskerLeft R.mapDerivedCategory (NatTrans.mapDerivedCategory α) ≫
          (Functor.mapDerivedCategoryComp R G').inv := by
  rw [← NatTrans.mapDerivedCategoryComp_whiskerLeft R G G' α, Iso.hom_inv_id_assoc]

/-- The derived natural transformation of `Q(η)`, for the unit `η` of `L' ⊣ R`, in terms of the unit
of the derived adjunction. -/
private theorem mapDerivedCategory_whiskerRight_unit (adj' : L' ⊣ R) :
    NatTrans.mapDerivedCategory (Functor.whiskerRight adj'.unit Q) =
      Functor.whiskerRight (Adjunction.mapDerivedCategory adj').unit Q.mapDerivedCategory ≫
        Functor.whiskerLeft L'.mapDerivedCategory (Functor.mapDerivedCategoryComp R Q).inv ≫
          (Functor.mapDerivedCategoryComp L' (R ⋙ Q)).inv := by
  rw [← Functor.mapDerivedCategoryComp_assoc_inv L' R Q]
  refine (cancel_epi (Functor.mapDerivedCategoryComp (𝟭 D) Q).inv).mp ?_
  rw [NatTrans.mapDerivedCategoryComp_whiskerRight (𝟭 D) (L' ⋙ R) adj'.unit Q,
    Adjunction.mapDerivedCategory_unit_eq adj',
    ← Functor.whiskerRight_mapDerivedCategoryIdIso_hom Q]
  simp only [Functor.whiskerRight_comp, Category.assoc]

/-- The derived natural transformation of `η T`, for the unit `η` of `L ⊣ T`, in terms of the unit
of the derived adjunction. -/
private theorem mapDerivedCategory_whiskerLeft_unit (adj : L ⊣ T) :
    NatTrans.mapDerivedCategory (Functor.whiskerLeft T adj.unit) =
      Functor.whiskerLeft T.mapDerivedCategory (Adjunction.mapDerivedCategory adj).unit ≫
        Functor.whiskerLeft T.mapDerivedCategory (Functor.mapDerivedCategoryComp L T).inv ≫
          (Functor.mapDerivedCategoryComp T (L ⋙ T)).inv := by
  refine (cancel_epi (Functor.mapDerivedCategoryComp T (𝟭 E)).inv).mp ?_
  rw [NatTrans.mapDerivedCategoryComp_whiskerLeft T (𝟭 E) (L ⋙ T) adj.unit,
    Adjunction.mapDerivedCategory_unit_eq adj,
    ← Functor.whiskerLeft_mapDerivedCategoryIdIso_hom T]
  simp only [Functor.whiskerLeft_comp, Category.assoc]

/-- The derived form of `factorUnit` is that of the derived functors. -/
private theorem mapDerivedCategory_factorUnit (adj' : L' ⊣ R) :
    NatTrans.mapDerivedCategory (Adjunction.factorUnit R Q T e adj') ≫
        (Functor.mapDerivedCategoryComp (R ⋙ L') T).hom ≫
        Functor.whiskerRight (Functor.mapDerivedCategoryComp R L').hom T.mapDerivedCategory =
      Adjunction.factorUnit R.mapDerivedCategory Q.mapDerivedCategory T.mapDerivedCategory
        ((Functor.mapDerivedCategoryComp R Q).symm ≪≫
          asIso (NatTrans.mapDerivedCategory e.hom))
        adj'.mapDerivedCategory := by
  have hassoc : Functor.whiskerRight (Functor.mapDerivedCategoryComp R L').inv
        (R ⋙ Q).mapDerivedCategory ≫ (Functor.mapDerivedCategoryComp (R ⋙ L') (R ⋙ Q)).inv =
      Functor.whiskerLeft R.mapDerivedCategory (Functor.mapDerivedCategoryComp L' (R ⋙ Q)).inv ≫
        (Functor.mapDerivedCategoryComp R ((L' ⋙ R) ⋙ Q)).inv :=
    Functor.mapDerivedCategoryComp_assoc_inv R L' (R ⋙ Q)
  have hex := Functor.whiskerLeft_comp_whiskerRight
    (Functor.mapDerivedCategoryComp R L').inv (NatTrans.mapDerivedCategory e.hom)
  have hww : Functor.whiskerLeft R.mapDerivedCategory (Functor.whiskerLeft L'.mapDerivedCategory
        (Functor.mapDerivedCategoryComp R Q).inv) =
      Functor.whiskerLeft (R.mapDerivedCategory ⋙ L'.mapDerivedCategory)
        (Functor.mapDerivedCategoryComp R Q).inv := rfl
  have hcancel : Functor.whiskerRight (Functor.mapDerivedCategoryComp R L').inv
          T.mapDerivedCategory ≫
        Functor.whiskerRight (Functor.mapDerivedCategoryComp R L').hom T.mapDerivedCategory =
      𝟙 _ := by
    rw [← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id']
  rw [Adjunction.factorUnit_eq R Q T e adj',
    Adjunction.factorUnit_eq R.mapDerivedCategory Q.mapDerivedCategory T.mapDerivedCategory
      ((Functor.mapDerivedCategoryComp R Q).symm ≪≫
        asIso (NatTrans.mapDerivedCategory e.hom)) adj'.mapDerivedCategory,
    NatTrans.mapDerivedCategory_comp, NatTrans.mapDerivedCategory_comp,
    mapDerivedCategory_whiskerLeft R (G := Q) (Functor.whiskerRight adj'.unit Q),
    mapDerivedCategory_whiskerRight_unit R Q adj', mapDerivedCategory_whiskerLeft (R ⋙ L') e.hom]
  simp only [Functor.whiskerLeft_comp, Category.assoc, hww]
  rw [← reassoc_of% hassoc]
  simp only [Iso.inv_hom_id_assoc]
  rw [← reassoc_of% hex, hcancel]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, asIso_hom, asIso_inv,
    Functor.whiskerLeft_comp, Category.assoc, Category.comp_id,
    ← NatTrans.inv_mapDerivedCategory]

/-- The transpose of the derived form of `factorLeftAdjointComparison` is `factorUnit` of the
derived functors. -/
private theorem whiskerLeft_derivedUnit_comp (adj : L ⊣ T) (adj' : L' ⊣ R) :
    Functor.whiskerLeft T.mapDerivedCategory (Adjunction.mapDerivedCategory adj).unit ≫
        Functor.whiskerRight ((Functor.mapDerivedCategoryComp T L).inv ≫
          NatTrans.mapDerivedCategory
            (Adjunction.factorLeftAdjointComparison R Q T e adj adj') ≫
          (Functor.mapDerivedCategoryComp R L').hom) T.mapDerivedCategory =
      Adjunction.factorUnit R.mapDerivedCategory Q.mapDerivedCategory T.mapDerivedCategory
        ((Functor.mapDerivedCategoryComp R Q).symm ≪≫
          asIso (NatTrans.mapDerivedCategory e.hom))
        adj'.mapDerivedCategory := by
  have hd := Adjunction.whiskerLeft_unit_comp_whiskerRight_factorLeftAdjointComparison
    R Q T e adj adj'
  have hwr : (Functor.mapDerivedCategoryComp (T ⋙ L) T).inv ≫
      NatTrans.mapDerivedCategory (Functor.whiskerRight
        (Adjunction.factorLeftAdjointComparison R Q T e adj adj') T) =
      Functor.whiskerRight (NatTrans.mapDerivedCategory
          (Adjunction.factorLeftAdjointComparison R Q T e adj adj')) T.mapDerivedCategory ≫
      (Functor.mapDerivedCategoryComp (R ⋙ L') T).inv :=
    NatTrans.mapDerivedCategoryComp_whiskerRight (T ⋙ L) (R ⋙ L')
      (Adjunction.factorLeftAdjointComparison R Q T e adj adj') T
  have hassoc := Functor.mapDerivedCategoryComp_assoc_inv T L T
  have h2 : NatTrans.mapDerivedCategory (Adjunction.factorUnit R Q T e adj') =
      Functor.whiskerLeft T.mapDerivedCategory (Adjunction.mapDerivedCategory adj).unit ≫
        Functor.whiskerRight ((Functor.mapDerivedCategoryComp T L).inv ≫
          NatTrans.mapDerivedCategory
            (Adjunction.factorLeftAdjointComparison R Q T e adj adj')) T.mapDerivedCategory ≫
        (Functor.mapDerivedCategoryComp (R ⋙ L') T).inv := by
    rw [← hd, NatTrans.mapDerivedCategory_comp, mapDerivedCategory_whiskerLeft_unit T adj,
      Functor.whiskerRight_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% hassoc, hwr]
  rw [← mapDerivedCategory_factorUnit R Q T e adj', h2]
  simp only [Functor.whiskerRight_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Let `R`, `Q` be exact functors with `e : R ⋙ Q ≅ T`, and `L ⊣ T` and `L' ⊣ R` adjunctions of
exact functors.  The derived form of `factorLeftAdjointComparison` is that of the derived
adjunctions. -/
theorem Adjunction.mapDerivedCategory_factorLeftAdjointComparison
    (adj : L ⊣ T) (adj' : L' ⊣ R) :
    (Functor.mapDerivedCategoryComp T L).inv ≫
        NatTrans.mapDerivedCategory
          (Adjunction.factorLeftAdjointComparison R Q T e adj adj') ≫
        (Functor.mapDerivedCategoryComp R L').hom =
      Adjunction.factorLeftAdjointComparison R.mapDerivedCategory Q.mapDerivedCategory
        T.mapDerivedCategory
        ((Functor.mapDerivedCategoryComp R Q).symm ≪≫
          asIso (NatTrans.mapDerivedCategory e.hom))
        adj.mapDerivedCategory adj'.mapDerivedCategory := by
  ext F
  apply (adj.mapDerivedCategory.homEquiv (T.mapDerivedCategory.obj F)
    ((R.mapDerivedCategory ⋙ L'.mapDerivedCategory).obj F)).injective
  rw [Adjunction.homEquiv_factorLeftAdjointComparison_app, Adjunction.homEquiv_unit]
  exact NatTrans.congr_app (whiskerLeft_derivedUnit_comp R Q T e adj adj') F

/-- Let `R`, `Q` be exact functors with `e : R ⋙ Q ≅ T`, and `L ⊣ T` and `L' ⊣ R` adjunctions of
exact functors.  The derived form of `factorLeftAdjointComparison` at an object is
`mayerVietorisGlueMap` of the derived adjunctions. -/
theorem mapDerivedCategory_factorLeftAdjointComparison_app_eq_mayerVietorisGlueMap
    (adj : L ⊣ T) (adj' : L' ⊣ R) (F : DerivedCategory A) :
    ((Functor.mapDerivedCategoryComp T L).inv ≫
        NatTrans.mapDerivedCategory
          (Adjunction.factorLeftAdjointComparison R Q T e adj adj') ≫
        (Functor.mapDerivedCategoryComp R L').hom).app F =
      mayerVietorisGlueMap adj.mapDerivedCategory adj'.mapDerivedCategory
        ((Functor.mapDerivedCategoryComp R Q).symm ≪≫
          asIso (NatTrans.mapDerivedCategory e.hom)) F := by
  rw [mayerVietorisGlueMap_eq_factorLeftAdjointComparison_app,
    Adjunction.mapDerivedCategory_factorLeftAdjointComparison]

end DerivedFactorComparison

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS (edsInter B S hS hsq).1
    (edsInter B S hS hsq).2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS (edsInter B S hS hsq).1
    (edsInter B S hS hsq).2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

section Open

variable [HasSheafify (smallEtaleRingedSite B S hS (edsOpen B S hS hsq).1
    (edsOpen B S hS hsq).2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS (edsOpen B S hS hsq).1
    (edsOpen B S hS hsq).2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]

/-- The derived form of `j_{P!}(-)|_P ⟶ j_{U!}(-)|_U`, for the open subspace `U` of an elementary
distinguished square and `P = U ×_X V`, is `mayerVietorisGlueMap` of the derived adjunctions. -/
theorem mapDerivedCategory_edsShriekOpenComparison_app
    (adjU : shriekU ⊣ edsRestrictOpen B S hS hsq)
    (adjP : shriekP ⊣ edsRestrictInter B S hS hsq)
    (F : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ((Functor.mapDerivedCategoryComp (edsRestrictInter B S hS hsq) shriekP).inv ≫
        NatTrans.mapDerivedCategory
          (edsShriekOpenComparison B S hS hsq adjU adjP) ≫
        (Functor.mapDerivedCategoryComp (edsRestrictOpen B S hS hsq) shriekU).hom).app F =
      mayerVietorisGlueMap adjP.mapDerivedCategory adjU.mapDerivedCategory
        ((Functor.mapDerivedCategoryComp (edsRestrictOpen B S hS hsq)
            (edsRestrictFst B S hS hsq)).symm ≪≫
          asIso (NatTrans.mapDerivedCategory (edsFactorIsoOpen B S hS hsq).hom)) F := by
  rw [edsShriekOpenComparison]
  exact mapDerivedCategory_factorLeftAdjointComparison_app_eq_mayerVietorisGlueMap
    _ _ _ _ adjP adjU F

end Open

section Etale

variable [HasSheafify (smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1
    (edsEtale B S hS hsq).2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1
    (edsEtale B S hS hsq).2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]

/-- The derived form of `j_{P!}(-)|_P ⟶ j_{V!}(-)|_V`, for the étale space `V` of an elementary
distinguished square and `P = U ×_X V`, is `mayerVietorisGlueMap` of the derived adjunctions. -/
theorem mapDerivedCategory_edsShriekEtaleComparison_app
    (adjV : shriekV ⊣ edsRestrictEtale B S hS hsq)
    (adjP : shriekP ⊣ edsRestrictInter B S hS hsq)
    (F : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ((Functor.mapDerivedCategoryComp (edsRestrictInter B S hS hsq) shriekP).inv ≫
        NatTrans.mapDerivedCategory
          (edsShriekEtaleComparison B S hS hsq adjV adjP) ≫
        (Functor.mapDerivedCategoryComp (edsRestrictEtale B S hS hsq) shriekV).hom).app F =
      mayerVietorisGlueMap adjP.mapDerivedCategory adjV.mapDerivedCategory
        ((Functor.mapDerivedCategoryComp (edsRestrictEtale B S hS hsq)
            (edsRestrictSnd B S hS hsq)).symm ≪≫
          asIso (NatTrans.mapDerivedCategory (edsFactorIsoEtale B S hS hsq).hom)) F := by
  rw [edsShriekEtaleComparison]
  exact mapDerivedCategory_factorLeftAdjointComparison_app_eq_mayerVietorisGlueMap
    _ _ _ _ adjP adjV F

end Etale

end AlgebraicGeometry.Space
