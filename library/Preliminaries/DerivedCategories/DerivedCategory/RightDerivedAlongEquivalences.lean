/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedAlongEquivalences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Preliminaries.CohomologyOfSheaves.EtaleCohomology.GlobalSectionsAlongIsomorphism
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Right derived functors and equivalences

Let `F : A ⥤ B` and `G : A' ⥤ B'` be additive functors of abelian categories, and `E_A : A ⥤ A'` and
`E_B : B ⥤ B'` additive equivalences with `F ⋙ E_B ≅ E_A ⋙ G`.  Then `RF ⋙ D(E_B) ≅ D(E_A) ⋙ RG` for
right derived functors `RF` and `RG` on the unbounded derived categories.

## Main definitions

* `DCAG.DerivedFunctor.rightDerivedCompMapDerivedCategoryIso`: this isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

variable {A A' B B' : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  [Category* A'] [Abelian A'] [HasDerivedCategory A']
  [Category* B] [Abelian B] [HasDerivedCategory B]
  [Category* B'] [Abelian B'] [HasDerivedCategory B']
  (F : A ⥤ B) (G : A' ⥤ B') [F.Additive] [G.Additive]
  (EA : A ⥤ A') (EB : B ⥤ B') [EA.Additive] [EB.Additive] [EA.IsEquivalence] [EB.IsEquivalence]
  (σ : F ⋙ EB ≅ EA ⋙ G)
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (αF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor αF (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  (RG : DerivedCategory A' ⥤ DerivedCategory B')
  (αG : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RG)
  [RG.IsRightDerivedFunctor αG (HomotopyCategory.quasiIso A' (ComplexShape.up ℤ))]

/-- The unit of the right derived functor `D(E_A) ⋙ RG` of `K(E_A) ⋙ K(G) ⋙ Qh`. -/
def precompMapDerivedCategoryUnit :
    EA.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      DerivedCategory.Qh ⋙ (EA.mapDerivedCategory ⋙ RG) :=
  ((Iso.refl _).hom ≫ Functor.whiskerLeft (EA.mapHomotopyCategory (ComplexShape.up ℤ)) αG ≫
      (Functor.associator _ _ _).inv) ≫
    Functor.whiskerRight EA.mapDerivedCategoryFactorsh.inv RG ≫ (Functor.associator _ _ _).hom

/-- `D(E_A) ⋙ RG` is a right derived functor of `K(E_A) ⋙ K(G) ⋙ Qh`. -/
theorem isRightDerivedFunctor_precompMapDerivedCategory :
    (EA.mapDerivedCategory ⋙ RG).IsRightDerivedFunctor (precompMapDerivedCategoryUnit G EA RG αG)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have := isEquivalence_mapHomotopyCategory EA
  have := isEquivalence_mapDerivedCategory EA
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  have : RG.IsLeftKanExtension αG := by
    rw [← Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _
      (HomotopyCategory.quasiIso A' (ComplexShape.up ℤ))]
    infer_instance
  exact isLeftKanExtension_comp_of_equivalence EA.mapDerivedCategoryFactorsh αG (Iso.refl _) _
    rfl

/-- The unit of the right derived functor `RF ⋙ D(E_B)` of `K(F) ⋙ Qh ⋙ D(E_B)`. -/
def postcompMapDerivedCategoryUnit :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ EB.mapDerivedCategory ⟶
      DerivedCategory.Qh ⋙ (RF ⋙ EB.mapDerivedCategory) :=
  Functor.whiskerRight αF EB.mapDerivedCategory ≫ (Functor.associator _ _ _).hom

/-- `RF ⋙ D(E_B)` is a right derived functor of `K(F) ⋙ Qh ⋙ D(E_B)`. -/
theorem isRightDerivedFunctor_postcompMapDerivedCategory :
    (RF ⋙ EB.mapDerivedCategory).IsRightDerivedFunctor
      (postcompMapDerivedCategoryUnit F EB RF αF)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have := isEquivalence_mapDerivedCategory EB
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  have : RF.IsLeftKanExtension αF := by
    rw [← Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    infer_instance
  exact (Functor.isLeftKanExtension_postcompose₂_iff RF αF EB.mapDerivedCategory).2 this

/-- The functors of which `RF ⋙ D(E_B)` and `D(E_A) ⋙ RG` are right derived functors are isomorphic.
-/
def mapHomotopyCategoryCompMapDerivedCategoryIso :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ EB.mapDerivedCategory ≅
      EA.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ EB.mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso σ (ComplexShape.up ℤ) ≪≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (EA ⋙ G)) (ComplexShape.up ℤ)).symm)
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _

/-- For additive equivalences `E_A` and `E_B` with `F ⋙ E_B ≅ E_A ⋙ G`, the isomorphism `RF ⋙ D(E_B)
≅ D(E_A) ⋙ RG`. -/
def rightDerivedCompMapDerivedCategoryIso :
    RF ⋙ EB.mapDerivedCategory ≅ EA.mapDerivedCategory ⋙ RG :=
  have := isRightDerivedFunctor_postcompMapDerivedCategory F EB RF αF
  have := isRightDerivedFunctor_precompMapDerivedCategory G EA RG αG
  Functor.rightDerivedNatIso _ _ (postcompMapDerivedCategoryUnit F EB RF αF)
    (precompMapDerivedCategoryUnit G EA RG αG) (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (mapHomotopyCategoryCompMapDerivedCategoryIso F G EA EB σ)

end DCAG.DerivedFunctor

end
