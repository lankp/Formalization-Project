/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryCompQh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The functors on derived categories induced by isomorphic compositions

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryCompIsoOfIso`: for exact functors `G`, `H`, `K` between
  abelian categories, an isomorphism `G ⋙ H ≅ K` induces an isomorphism of the functors on derived
  categories.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]

/-- The composition of the functors that `G` and `H` induce on derived categories lifts the
composition of those on homotopy categories. -/
instance liftingMapDerivedCategoryCompQh (G : C₁ ⥤ C₂) (H : C₂ ⥤ C₃)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    Localization.Lifting DerivedCategory.Qh
      (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ))
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh))
      (G.mapDerivedCategory ⋙ H.mapDerivedCategory) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight G.mapDerivedCategoryFactorsh H.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (G.mapHomotopyCategory (ComplexShape.up ℤ))
          H.mapDerivedCategoryFactorsh⟩

variable {G : C₁ ⥤ C₂} {H : C₂ ⥤ C₃} {K : C₁ ⥤ C₃}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]

/-- For exact functors, an isomorphism `e : G ⋙ H ≅ K` induces an isomorphism from the functor that
`K` induces on derived categories to the composition of those that `G` and `H` induce. -/
def mapDerivedCategoryCompIsoOfIso (e : G ⋙ H ≅ K) :
    K.mapDerivedCategory ≅ G.mapDerivedCategory ⋙ H.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Qh (HomotopyCategory.quasiIso C₁ (ComplexShape.up ℤ))
    _ _ _ _
    (Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _)

end CategoryTheory.Functor

end
