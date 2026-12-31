/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/MapDerivedCategoryJunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory

/-!
# The comparison of composite derived functors on the class of a complex

An isomorphism `e : F ⋙ G ≅ H` of exact functors between abelian categories induces an isomorphism
`F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory`,
`Dualizing.mapDerivedCategoryCompNatIso`.  This file computes its component at the class `Q(A)` of a
cochain complex `A`.

## Main results

* `Dualizing.mapDerivedCategoryCompNatIso_hom_app_Q`: the component at `Q(A)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

-- `comp_preservesFiniteLimits` and `comp_preservesFiniteColimits` are lemmas rather than
-- instances, and exactness of `F ⋙ G` is needed to state the lemmas below.
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace Dualizing

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
  [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The component of `Dualizing.mapDerivedCategoryCompNatIso` at the class of a complex `A` is the
isomorphism `e` in each degree, conjugated by the comparisons of `F`, `G` and `H` with their
derived functors. -/
theorem mapDerivedCategoryCompNatIso_hom_app_Q (e : F ⋙ G ≅ H) (A : CochainComplex C ℤ) :
    (mapDerivedCategoryCompNatIso F G H e).hom.app (DerivedCategory.Q.obj A) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app A) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app A) ≫
        H.mapDerivedCategoryFactors.inv.app A := by
  simp [mapDerivedCategoryCompNatIso, Localization.liftNatIso, Localization.liftNatTrans_app]

end Dualizing
