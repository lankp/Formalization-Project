/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisGlueingTag.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueMapComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueObject
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisRestrictComparison

/-!
# Glueing objects and morphisms on an elementary distinguished square

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces and `P = U ×_X V`.
Objects of `D(𝒪_U)` and `D(𝒪_V)` with an isomorphism over `P` come from an object of `D(𝒪_X)`, and
morphisms from them that agree over `P` come from a morphism.

## Main results

* `AlgebraicGeometry.Space.mem_distTriang_mayerVietorisGlueMap`: the Mayer–Vietoris triangle.
* `AlgebraicGeometry.Space.exists_hom_of_glueData_of_isElementaryDistinguishedSquare`
* `AlgebraicGeometry.Space.exists_glued_object_and_hom`

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08HB](https://stacks.math.columbia.edu/tag/08HB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

section Data

variable [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square and `P = U ×_X V`, and let `j_{Y!}`
be left adjoint to the restriction to `Y = U, V, P`.  Each object `F` of `D(𝒪_X)` has a
distinguished triangle `j_{P!}F|_P ⟶ j_{U!}F|_U ⊕ j_{V!}F|_V ⟶ F ⟶ (j_{P!}F|_P)[1]` whose first map
is the difference of the maps `mayerVietorisGlueMap` and whose second is the sum of the counits. -/
theorem mem_distTriang_mayerVietorisGlueMap (adjU : shriekU ⊣ edsRestrictOpen B S hS hsq)
    (adjV : shriekV ⊣ edsRestrictEtale B S hS hsq)
    (adjP : shriekP ⊣ edsRestrictInter B S hS hsq)
    (F : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ δ, Triangle.mk
        (biprod.lift
          (mayerVietorisGlueMap adjP.mapDerivedCategory adjU.mapDerivedCategory
            (edsDerivedRestrictCompOpen B S hS hsq) F)
          (-(mayerVietorisGlueMap adjP.mapDerivedCategory adjV.mapDerivedCategory
            (edsDerivedRestrictCompEtale B S hS hsq) F)))
        (biprod.desc (adjU.mapDerivedCategory.counit.app F)
          (adjV.mapDerivedCategory.counit.app F)) δ ∈
      distTriang (DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) := by
  obtain ⟨δ, hδ⟩ := mem_distTriang_mayerVietoris B S hS hsq adjU adjV
    (edsShriekOpenComparison B S hS hsq adjU adjP)
    (edsShriekEtaleComparison B S hS hsq adjV adjP)
    (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP)
    (fun G ↦ shortExact_edsShriekMayerVietoris B S hS hsq adjU adjV adjP G) F
  have hU := mapDerivedCategory_edsShriekOpenComparison_app B S hS hsq adjU adjP F
  have hV := mapDerivedCategory_edsShriekEtaleComparison_app B S hS hsq adjV adjP F
  rw [edsDerivedRestrictCompOpen_eq] at hU
  rw [edsDerivedRestrictCompEtale_eq] at hV
  simp only [NatTrans.comp_app] at hU hV
  refine ⟨δ ≫ ((Functor.mapDerivedCategoryComp (edsRestrictInter B S hS hsq)
      shriekP).hom.app F)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _
    ((Functor.mapDerivedCategoryComp (edsRestrictInter B S hS hsq) shriekP).app F).symm
    (biprod.mapIso
      ((Functor.mapDerivedCategoryComp (edsRestrictOpen B S hS hsq) shriekU).app F).symm
      ((Functor.mapDerivedCategoryComp (edsRestrictEtale B S hS hsq) shriekV).app F).symm)
    (Iso.refl F) ?_ ?_ ?_)⟩
  · refine biprod.hom_ext _ _ ?_ ?_
    · simp [← hU]
    · simp [← hV]
  · exact biprod.hom_ext' _ _ (by simp [Adjunction.derivedCounit_app])
      (by simp [Adjunction.derivedCounit_app])
  · simp

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square and `P = U ×_X V`.  Let `F` in
`D(𝒪_X)` have isomorphisms `f : F|_U ⟶ A` and `g : F|_V ⟶ Bo`, and let `c = g|_P ∘ f^{-1}|_P`.  For
morphisms `a : A ⟶ E|_U` and `b : Bo ⟶ E|_V` with `a|_P = b|_P ∘ c` there is a morphism `φ : F ⟶ E`
with `φ|_U = a ∘ f` and `φ|_V = b ∘ g`. -/
theorem exists_hom_of_glueData_of_isElementaryDistinguishedSquare
    (adjU : shriekU ⊣ edsRestrictOpen B S hS hsq)
    (adjV : shriekV ⊣ edsRestrictEtale B S hS hsq)
    (adjP : shriekP ⊣ edsRestrictInter B S hS hsq)
    (F E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    {A : DerivedCategory
      (Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2)}
    {Bo : DerivedCategory
      (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2)}
    (f : (edsRestrictOpen B S hS hsq).mapDerivedCategory.obj F ≅ A)
    (g : (edsRestrictEtale B S hS hsq).mapDerivedCategory.obj F ≅ Bo)
    (c : (edsRestrictFst B S hS hsq).mapDerivedCategory.obj A ≅
      (edsRestrictSnd B S hS hsq).mapDerivedCategory.obj Bo)
    (hc : c.hom = (edsRestrictFst B S hS hsq).mapDerivedCategory.map f.inv ≫
      (edsDerivedRestrictCompOpen B S hS hsq).hom.app F ≫
        (edsDerivedRestrictCompEtale B S hS hsq).inv.app F ≫
        (edsRestrictSnd B S hS hsq).mapDerivedCategory.map g.hom)
    (a : A ⟶ (edsRestrictOpen B S hS hsq).mapDerivedCategory.obj E)
    (b : Bo ⟶ (edsRestrictEtale B S hS hsq).mapDerivedCategory.obj E)
    (hab : (edsRestrictFst B S hS hsq).mapDerivedCategory.map a ≫
        (edsDerivedRestrictCompOpen B S hS hsq).hom.app E =
      c.hom ≫ (edsRestrictSnd B S hS hsq).mapDerivedCategory.map b ≫
        (edsDerivedRestrictCompEtale B S hS hsq).hom.app E) :
    ∃ φ : F ⟶ E,
      (edsRestrictOpen B S hS hsq).mapDerivedCategory.map φ = f.hom ≫ a ∧
        (edsRestrictEtale B S hS hsq).mapDerivedCategory.map φ = g.hom ≫ b := by
  obtain ⟨δ, hT⟩ := mem_distTriang_mayerVietorisGlueMap B S hS hsq adjU adjV adjP F
  have hff : (edsRestrictFst B S hS hsq).mapDerivedCategory.map f.hom ≫
      (edsRestrictFst B S hS hsq).mapDerivedCategory.map f.inv = 𝟙 _ := by
    rw [← Functor.map_comp, f.hom_inv_id, CategoryTheory.Functor.map_id]
  refine exists_hom_of_restrictionPair adjP.mapDerivedCategory adjU.mapDerivedCategory
    adjV.mapDerivedCategory (edsDerivedRestrictCompOpen B S hS hsq)
    (edsDerivedRestrictCompEtale B S hS hsq) δ hT _ _ ?_
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [hab, hc]
  simp only [Category.assoc]
  rw [reassoc_of% hff]
  simp

end Data

section Canonical

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square and `P = U ×_X V`.  For `A` in
`D(𝒪_U)`, `Bo` in `D(𝒪_V)` and an isomorphism `c : A|_P ⟶ Bo|_P` there are `F` in `D(𝒪_X)` and
isomorphisms `f : F|_U ⟶ A` and `g : F|_V ⟶ Bo` with `c = g|_P ∘ f^{-1}|_P`.  Morphisms `a : A ⟶
E|_U` and `b : Bo ⟶ E|_V` with `a|_P = b|_P ∘ c` come from a morphism `F ⟶ E`. -/
@[stacks 08HB]
theorem exists_glued_object_and_hom
    (A : DerivedCategory
      (Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2))
    (Bo : DerivedCategory
      (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2))
    (c : (edsRestrictFst B S hS hsq).mapDerivedCategory.obj A ≅
      (edsRestrictSnd B S hS hsq).mapDerivedCategory.obj Bo) :
    ∃ (F : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
      (f : (edsRestrictOpen B S hS hsq).mapDerivedCategory.obj F ≅ A)
      (g : (edsRestrictEtale B S hS hsq).mapDerivedCategory.obj F ≅ Bo),
      c.hom = (edsRestrictFst B S hS hsq).mapDerivedCategory.map f.inv ≫
          (edsDerivedRestrictCompOpen B S hS hsq).hom.app F ≫
            (edsDerivedRestrictCompEtale B S hS hsq).inv.app F ≫
            (edsRestrictSnd B S hS hsq).mapDerivedCategory.map g.hom ∧
        ∀ (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
          (a : A ⟶ (edsRestrictOpen B S hS hsq).mapDerivedCategory.obj E)
          (b : Bo ⟶ (edsRestrictEtale B S hS hsq).mapDerivedCategory.obj E),
          (edsRestrictFst B S hS hsq).mapDerivedCategory.map a ≫
              (edsDerivedRestrictCompOpen B S hS hsq).hom.app E =
            c.hom ≫ (edsRestrictSnd B S hS hsq).mapDerivedCategory.map b ≫
              (edsDerivedRestrictCompEtale B S hS hsq).hom.app E →
          ∃ φ : F ⟶ E,
            (edsRestrictOpen B S hS hsq).mapDerivedCategory.map φ = f.hom ≫ a ∧
              (edsRestrictEtale B S hS hsq).mapDerivedCategory.map φ = g.hom ≫ b := by
  obtain ⟨F, f, g, hc⟩ := exists_glued_object B S hS hsq A Bo c
  exact ⟨F, f, g, hc, fun E a b hab ↦
    exists_hom_of_glueData_of_isElementaryDistinguishedSquare B S hS hsq
      (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq))
      (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq))
      (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq)) F E f g c hc a b hab⟩

end Canonical

end AlgebraicGeometry.Space
