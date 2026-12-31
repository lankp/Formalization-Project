/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/PostcomposedTotalRightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The right derived functor of a composition with an exact functor

Let `A` be a Grothendieck abelian category, `F : A ⥤ B₁` an additive functor and `G : B₁ ⥤ B₂` an
exact functor.  Then `RF ⋙ G.mapDerivedCategory ≅ R(F ⋙ G)` on `D(A)`.

## Main definitions

* `DCAG.Cohomology.SiteCohomologyPresheaf.totalRightDerivedMapDerivedCategoryIso`: this isomorphism.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.SiteCohomologyPresheaf

universe v₁ v₂ v₃ u₁ u₂ u₃ wG wD wD₁ wD₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
    [HasDerivedCategory.{wD} A]
  {B₁ : Type u₂} [Category.{v₂} B₁] [Abelian B₁] [HasDerivedCategory.{wD₁} B₁]
  {B₂ : Type u₃} [Category.{v₃} B₂] [Abelian B₂] [HasDerivedCategory.{wD₂} B₂]
  (F : A ⥤ B₁) [F.Additive]
  (G : B₁ ⥤ B₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The two functors `K(A) ⥤ D(B₂)` given by `F` and `G`, with `G` applied to complexes or in the
derived category, are isomorphic. -/
def mapDerivedCategorySourceIso :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ G.mapDerivedCategory ≅
      (F ⋙ G).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      G.mapDerivedCategoryFactorsh ≪≫
    Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G))
      (ComplexShape.up ℤ)) DerivedCategory.Qh

/-- For `F` additive and `G` exact, `RF ⋙ G.mapDerivedCategory ≅ R(F ⋙ G)`. -/
def totalRightDerivedMapDerivedCategoryIso :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙
        G.mapDerivedCategory ≅
      ((F ⋙ G).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let Fh := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let FGh := (F ⋙ G).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  have := isRightDerivedFunctor_totalRightDerived_comp (A := A) Fh G.mapDerivedCategory
  Functor.rightDerivedNatIso (Fh.totalRightDerived DerivedCategory.Qh W ⋙ G.mapDerivedCategory)
    (FGh.totalRightDerived DerivedCategory.Qh W)
    (totalRightDerivedCompUnit Fh G.mapDerivedCategory)
    (FGh.totalRightDerivedUnit DerivedCategory.Qh W) W (mapDerivedCategorySourceIso F G)

end DCAG.Cohomology.SiteCohomologyPresheaf

end
