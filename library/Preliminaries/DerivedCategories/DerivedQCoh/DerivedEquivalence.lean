/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/DerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# The derived equivalence of an equivalence of abelian categories

## Main definitions

* `CategoryTheory.Equivalence.mapDerivedCategory`: the equivalence `D(C₁) ≌ D(C₂)` that an
  equivalence `C₁ ≌ C₂` of abelian categories induces.
-/

@[expose] public noncomputable section

open CategoryTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (E : C₁ ≌ C₂) [E.functor.Additive]

namespace CategoryTheory.Equivalence

/-- The equivalence `D(C₁) ≌ D(C₂)` induced by an equivalence `E : C₁ ≌ C₂` of abelian
categories. -/
def mapDerivedCategory : DerivedCategory C₁ ≌ DerivedCategory C₂ :=
  Localization.equivalence
    DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso C₂ (ComplexShape.up ℤ))
    (E.functor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    E.functor.mapDerivedCategory
    (E.inverse.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    E.inverse.mapDerivedCategory
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.inverse.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E.mapHomologicalComplex (ComplexShape.up ℤ)).unitIso.symm _ ≪≫
      Functor.leftUnitor _)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E.mapHomologicalComplex (ComplexShape.up ℤ)).counitIso _ ≪≫
      Functor.leftUnitor _)

/-- The functor of `E.mapDerivedCategory` is the functor on derived categories that `E.functor`
induces. -/
@[simp]
lemma mapDerivedCategory_functor :
    E.mapDerivedCategory.functor = E.functor.mapDerivedCategory :=
  rfl

/-- The inverse of `E.mapDerivedCategory` is the functor on derived categories that `E.inverse`
induces. -/
@[simp]
lemma mapDerivedCategory_inverse :
    E.mapDerivedCategory.inverse = E.inverse.mapDerivedCategory :=
  rfl

end CategoryTheory.Equivalence

/-- The functor `D(C₁) ⥤ D(C₂)` induced by an equivalence of abelian categories `C₁ ≌ C₂` is an
equivalence. -/
instance DCAG.DerivedQCoh.isEquivalence_mapDerivedCategory :
    E.functor.mapDerivedCategory.IsEquivalence :=
  E.mapDerivedCategory.isEquivalence_functor

end
