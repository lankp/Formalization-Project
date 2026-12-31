/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsRingIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Exact equivalences and derived categories

An equivalence of abelian categories induces an equivalence of the derived categories. For a ring
isomorphism `ε`, restriction of scalars along `ε⁻¹` is left adjoint to restriction along `ε`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₂ w₁ u

namespace DCAG.DerivedRingIso

section DerivedEquivalence

variable {C₁ : Type*} [Category C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁)

/-- An equivalence of abelian categories, given by exact functors `F` and `G`, induces an
equivalence of the derived categories. -/
theorem isEquivalence_mapDerivedCategory
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : 𝟭 C₁ ≅ F ⋙ G) (ν : G ⋙ F ≅ 𝟭 C₂) :
    F.mapDerivedCategory.IsEquivalence :=
  (CategoryTheory.Equivalence.mk F.mapDerivedCategory G.mapDerivedCategory
    (DCAG.Homology.mapDerivedCategoryIdIso.symm ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ η ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G)
    ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso G F).symm ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ ν ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso)).isEquivalence_functor

end DerivedEquivalence

variable {R R₂ : Type u} [CommRing R] [CommRing R₂]

/-- Restriction of scalars along the inverse of a ring isomorphism `ε` is left adjoint to
restriction along `ε`. -/
def adjRestrictScalarsOfInv (ε : R →+* R₂) (ε' : R₂ →+* R)
    (h₁ : ∀ x, ε' (ε x) = x) (h₂ : ∀ y, ε (ε' y) = y) :
    ModuleCat.restrictScalars.{u, u, u} ε' ⊣ ModuleCat.restrictScalars.{u, u, u} ε :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, u}
    ({ ε with invFun := ε', left_inv := h₁, right_inv := h₂ } : R ≃+* R₂)).symm.toAdjunction

end DCAG.DerivedRingIso
