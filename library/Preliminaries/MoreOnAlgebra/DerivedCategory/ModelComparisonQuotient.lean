/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport

/-!
# The comparison of two localizations of the homotopy category on complexes

The isomorphism `DCAG.DerivedModel.shrinkComparisonQhIso` relates the localizations of the homotopy
category in the standard derived category of a Grothendieck abelian category and in that with
morphisms in `w`. This file computes it on the class of a complex, in terms of the isomorphisms
between the localizations of the homotopy category and those of complexes.

## Main results

* `DCAG.DerivedModel.shrinkComparisonQhIso_hom_app_quotient`: its value on the class of a complex.
* `DCAG.DerivedModel.shrinkComparisonQhIso_inv_app_quotient`: the value of the inverse.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u v w

namespace DCAG.DerivedModel

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- If `e = a ≫ G(b⁻¹)`, then `e⁻¹ = G(b) ≫ a⁻¹`. -/
private theorem inv_eq_of_hom_eq_aux {D E : Type*} [Category D] [Category E] (G : D ⥤ E)
    {X Y : D} {P : E} (a : P ≅ G.obj Y) (b : X ≅ Y) (e : P ≅ G.obj X)
    (h : e.hom = a.hom ≫ G.map b.inv) : e.inv = G.map b.hom ≫ a.inv := by
  refine Iso.inv_ext ?_
  simp [h]

/-- Identities in a composite of four morphisms can be left out. -/
private theorem id_comp_comp_id_aux {E : Type*} [Category E] {P Q R : E} (a : P ⟶ Q) (g : Q ⟶ R) :
    a ≫ 𝟙 Q ≫ g ≫ 𝟙 R = a ≫ g := by
  simp

/-- If `e = g ≫ a⁻¹`, then `e ≫ a = g`. -/
private theorem inv_comp_aux {E : Type*} [Category E] {P Q R : E} (g : P ⟶ R) (a : Q ≅ R)
    (e : P ⟶ Q) (h : e = g ≫ a.inv) : e ≫ a.hom = g := by
  simp [h]

/-- If `e = a ≫ G(b⁻¹)`, then `e ≫ G(b) = a`. -/
private theorem comp_map_hom_aux {D E : Type*} [Category D] [Category E] (G : D ⥤ E)
    {X Y : D} {P : E} (a : P ⟶ G.obj Y) (b : X ≅ Y) (e : P ⟶ G.obj X)
    (h : e = a ≫ G.map b.inv) : e ≫ G.map b.hom = a := by
  simp [h]

/-- If `e = G(b) ≫ a⁻¹`, then `G(b⁻¹) ≫ e = a⁻¹`. -/
private theorem map_comp_aux {D E : Type*} [Category D] [Category E] (G : D ⥤ E)
    {X Y : D} {P : E} (b : X ≅ Y) (a : P ≅ G.obj Y) (e : G.obj X ⟶ P)
    (h : e = G.map b.hom ≫ a.inv) : G.map b.inv ≫ e = a.inv := by
  simp [h]

/-- The value of `shrinkComparisonQhIso` on the class of a complex is the composite of the
isomorphisms between the localizations of the homotopy category and of complexes for the two derived
categories. -/
theorem shrinkComparisonQhIso_hom_app_quotient (K : CochainComplex C ℤ) :
    (shrinkComparisonQhIso.{u, v, w} C).hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      (@DerivedCategory.quotientCompQhIso C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).hom.app K ≫
        (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor.map
          ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).inv.app
            K) := by
  change (@DerivedCategory.quotientCompQhIso C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).hom.app K ≫
    𝟙 _ ≫ (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor.map
      ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).inv.app K) ≫
    𝟙 _ = _
  exact id_comp_comp_id_aux _ _

/-- The value of the inverse of `shrinkComparisonQhIso` on the class of a complex. -/
theorem shrinkComparisonQhIso_inv_app_quotient (K : CochainComplex C ℤ) :
    (shrinkComparisonQhIso.{u, v, w} C).inv.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor.map
          ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).hom.app K) ≫
        (@DerivedCategory.quotientCompQhIso C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).inv.app K :=
  inv_eq_of_hom_eq_aux (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor
    ((@DerivedCategory.quotientCompQhIso C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).app K)
    ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).app K)
    ((shrinkComparisonQhIso.{u, v, w} C).app
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K))
    (shrinkComparisonQhIso_hom_app_quotient C K)

/-- The inverse of `shrinkComparisonQhIso` on the class of a complex, composed with the isomorphism
for the derived category with morphisms in `w`. -/
@[reassoc]
theorem shrinkComparisonQhIso_inv_app_quotient_comp (K : CochainComplex C ℤ) :
    (shrinkComparisonQhIso.{u, v, w} C).inv.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
      (@DerivedCategory.quotientCompQhIso C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).hom.app K =
      (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor.map
          ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).hom.app K) :=
  inv_comp_aux _ ((@DerivedCategory.quotientCompQhIso C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).app K) _
    (shrinkComparisonQhIso_inv_app_quotient C K)

/-- The image of the isomorphism for the standard derived category, composed with the inverse of
`shrinkComparisonQhIso` on the class of a complex, is the isomorphism for the derived category with
morphisms in `w`. -/
@[reassoc]
theorem map_quotientCompQhIso_inv_app_comp_shrinkComparisonQhIso_inv_app
    (K : CochainComplex C ℤ) :
    (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor.map
        ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).inv.app K) ≫
      (shrinkComparisonQhIso.{u, v, w} C).inv.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      (@DerivedCategory.quotientCompQhIso C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).inv.app K :=
  map_comp_aux (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor
    ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).app K)
    ((@DerivedCategory.quotientCompQhIso C _ _
      (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).app K) _
    (shrinkComparisonQhIso_inv_app_quotient C K)

/-- The value of `shrinkComparisonQhIso` on the class of a complex, composed with the image of the
isomorphism for the standard derived category. -/
@[reassoc]
theorem shrinkComparisonQhIso_hom_app_quotient_comp (K : CochainComplex C ℤ) :
    (shrinkComparisonQhIso.{u, v, w} C).hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ≫
      (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor.map
        ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).hom.app K) =
      (@DerivedCategory.quotientCompQhIso C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C)).hom.app K :=
  comp_map_hom_aux (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor _
    ((@DerivedCategory.quotientCompQhIso C _ _ (HasDerivedCategory.standard C)).app K) _
    (shrinkComparisonQhIso_hom_app_quotient C K)

end DCAG.DerivedModel
