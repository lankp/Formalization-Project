/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomBaseChange/Conservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree

/-!
# Exact functors on derived categories and cohomology

Let `F : C₁ ⥤ C₂` be an exact functor of abelian categories. The induced functor of derived
categories commutes with cohomology. If `F` reflects isomorphisms, so does the induced functor.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso`: the isomorphism
  `Hⁿ(F(X)) ≅ F(Hⁿ(X))` for `X` in the derived category.

## Main results

* `CategoryTheory.Functor.reflectsIsomorphisms_mapDerivedCategory`: the induced functor reflects
  isomorphisms if `F` does.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory Limits

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor of derived categories induced by an exact functor `F` commutes with cohomology:
`Hⁿ(F(X)) ≅ F(Hⁿ(X))`. On complexes it is the isomorphism for the cohomology of a complex. -/
noncomputable def mapDerivedCategoryCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n ≅
      DerivedCategory.homologyFunctor C₁ n ⋙ F := by
  let : Localization.Lifting (DerivedCategory.Q (C := C₁))
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor C₂ (ComplexShape.up ℤ) n)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n) :=
    ⟨associator _ _ _ ≪≫ isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ n)⟩
  let : Localization.Lifting (DerivedCategory.Q (C := C₁))
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (ComplexShape.up ℤ) n ⋙ F)
      (DerivedCategory.homologyFunctor C₁ n ⋙ F) :=
    ⟨associator _ _ _ ≪≫ isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ n) _⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) _ _ _ _
    (F.mapHomologicalComplexHomologyFunctorIso n)

/-- If an exact functor reflects isomorphisms, so does the induced functor of derived categories. -/
instance reflectsIsomorphisms_mapDerivedCategory [F.ReflectsIsomorphisms] :
    F.mapDerivedCategory.ReflectsIsomorphisms where
  reflects φ _ := (DerivedCategory.isIso_iff C₁ φ).mpr fun n ↦
    have : IsIso (F.map ((DerivedCategory.homologyFunctor C₁ n).map φ)) :=
      (NatIso.isIso_map_iff (F.mapDerivedCategoryCompHomologyFunctorIso n) φ).mp
        (inferInstanceAs
          (IsIso ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategory.map φ))))
    isIso_of_reflects_iso _ F

end CategoryTheory.Functor
