/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/MapHomologicalComplexBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal

/-!
# Braided functors on complexes

Let `F : C ⥤ D` be an additive braided functor between symmetric monoidal categories that preserves
the coproducts in total complexes. Its functor on complexes commutes with the braidings of the
tensor product of complexes, which have the sign `(-1)^{pq}` in bidegree `(p, q)`.

## Main results

* `CategoryTheory.Functor.mapHomologicalComplexTensorator_braiding`: the statement above.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v v' u u'

attribute [local instance] CochainComplex.symmetricCategory

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [SymmetricCategory C] [HasZeroObject C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The braiding of complexes on the summand of bidegree `(p, q)`. -/
@[reassoc]
lemma ιTensorObj_braiding (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n)
    (h' : q + p = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫ (β_ K L).hom.f n =
      ((p * q).negOnePow : ℤˣ) • ((β_ (K.X p) (L.X q)).hom ≫
        HomologicalComplex.ιTensorObj L K q p n h') :=
  ιTensorObj_koszulBraiding K L p q n h

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [MonoidalCategory C] [MonoidalCategory D] [Preadditive C] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [SymmetricCategory C] [SymmetricCategory D]
  [HasZeroObject C] [HasZeroObject D]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [(curriedTensor D).Additive] [∀ X₁ : D, ((curriedTensor D).obj X₁).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X₁)]
  [∀ X₂ : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (F : C ⥤ D) [F.Additive] [F.Braided]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⁻¹' {n})) F]

/-- The tensorator of the functor on complexes given by a braided functor commutes with the
braidings. -/
lemma mapHomologicalComplexTensorator_braiding (K L : CochainComplex C ℤ) :
    (mapHomologicalComplexTensorator F K L).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (β_ K L).hom =
      (β_ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)).hom ≫
        (mapHomologicalComplexTensorator F L K).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  have h : p + q = n := hpq
  have h' : q + p = n := by lia
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  rw [ι_mapHomologicalComplexTensorator_hom_assoc, ← F.map_comp,
    CochainComplex.ιTensorObj_braiding K L p q n h h', F.map_units_smul, F.map_comp,
    Linear.comp_units_smul, CochainComplex.ιTensorObj_braiding_assoc
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) p q n h h',
    Linear.units_smul_comp, Category.assoc, ι_mapHomologicalComplexTensorator_hom,
    Functor.LaxBraided.braided_assoc]
  rfl

end CategoryTheory.Functor
