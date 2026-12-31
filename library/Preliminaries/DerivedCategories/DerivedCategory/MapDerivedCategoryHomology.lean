/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose

/-!
# An exact functor commutes with the homology of the derived category

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryHomologyIso`: for an exact additive functor
  `F : C₁ ⥤ C₂` between abelian categories, the isomorphism `Hⁿ(F(K)) ≅ F(Hⁿ(K))`, natural in
  `K : D(C₁)`.

## Main results

* `CategoryTheory.Functor.isIso_mapDerivedCategory_map_iff`: `F` carries a morphism `φ` of `D(C₁)`
  to an isomorphism if and only if it carries every `Hⁿ(φ)` to one.
-/

@[expose] public section

universe w₁ w₂ v₁ v₂ u₁ u₂ t

open CategoryTheory Category Limits

namespace CategoryTheory.Functor

variable {ι : Type t} {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section Derived

variable [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂]

/-- For an exact additive functor `F`, the isomorphism `Hⁿ(F(M)) ≅ F(Hⁿ(M))`, natural in the complex
`M`. -/
noncomputable def mapDerivedCategoryHomologyIsoAux (n : ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        DerivedCategory.homologyFunctor C₂ n ≅
      DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C₁ n ⋙ F :=
  associator .. ≪≫
    isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ n) ≪≫
    F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n ≪≫
    isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n).symm F ≪≫
    associator ..

/-- For an exact additive functor `F : C₁ ⥤ C₂` between abelian categories, the isomorphism
`Hⁿ(F(K)) ≅ F(Hⁿ(K))`, natural in `K : D(C₁)`. -/
noncomputable def mapDerivedCategoryHomologyIso (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n ≅
      DerivedCategory.homologyFunctor C₁ n ⋙ F :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      DerivedCategory.homologyFunctor C₂ n)
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C₁ n ⋙ F)
    (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n)
    (DerivedCategory.homologyFunctor C₁ n ⋙ F)
    (F.mapDerivedCategoryHomologyIsoAux n)

/-- For a morphism `φ` of `D(C₁)`, `Hⁿ(F(φ))` is an isomorphism if and only if `F(Hⁿ(φ))` is. -/
lemma isIso_homologyFunctor_map_mapDerivedCategory_map_iff {K L : DerivedCategory C₁} (φ : K ⟶ L)
    (n : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategory.map φ)) ↔
      IsIso (F.map ((DerivedCategory.homologyFunctor C₁ n).map φ)) :=
  NatIso.isIso_map_iff (F.mapDerivedCategoryHomologyIso n) φ

/-- An exact additive functor `F` carries a morphism `φ` of `D(C₁)` to an isomorphism if and only if
it carries every `Hⁿ(φ)` to one. -/
lemma isIso_mapDerivedCategory_map_iff {K L : DerivedCategory C₁} (φ : K ⟶ L) :
    IsIso (F.mapDerivedCategory.map φ) ↔
      ∀ n : ℤ, IsIso (F.map ((DerivedCategory.homologyFunctor C₁ n).map φ)) :=
  (DerivedCategory.isIso_iff _ (F.mapDerivedCategory.map φ)).trans <|
    forall_congr' fun n ↦ F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff φ n

end Derived

end CategoryTheory.Functor

end
