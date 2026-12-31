/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/MapDerivedCategorySquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Squares of exact functors on derived categories

A square of exact functors between abelian categories that commutes up to isomorphism induces such a
square of functors between the derived categories.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategorySquareIso`: the isomorphism of the composites.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]
  {C₄ : Type u₄} [Category.{v₄} C₄] [Abelian C₄] [HasDerivedCategory.{w₄} C₄]
  {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄}
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]

/-- An isomorphism `T ⋙ R ≅ L ⋙ B` between composites of exact functors induces an isomorphism
between the composites of the functors on derived categories. -/
def mapDerivedCategorySquareIso (e : T ⋙ R ≅ L ⋙ B) :
    T.mapDerivedCategory ⋙ R.mapDerivedCategory ≅
      L.mapDerivedCategory ⋙ B.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ T.mapDerivedCategory ⋙ R.mapDerivedCategory)
    (DerivedCategory.Q ⋙ L.mapDerivedCategory ⋙ B.mapDerivedCategory) _ _
    (Functor.isoWhiskerRight T.mapDerivedCategoryFactors R.mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (T.mapHomologicalComplex (ComplexShape.up ℤ))
        R.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) DerivedCategory.Q ≪≫
      (Functor.isoWhiskerLeft (L.mapHomologicalComplex (ComplexShape.up ℤ))
        B.mapDerivedCategoryFactors).symm ≪≫
      (Functor.isoWhiskerRight L.mapDerivedCategoryFactors B.mapDerivedCategory).symm)

end CategoryTheory.Functor
