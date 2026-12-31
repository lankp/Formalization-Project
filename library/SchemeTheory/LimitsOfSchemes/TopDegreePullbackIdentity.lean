/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreePullbackIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree

/-!
# Single complexes in the homotopy category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction HomologicalComplex

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback

section Generic

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
  (T : C₁ ⥤ C₂) [T.Additive]

/-- The component at `M` of `CategoryTheory.Functor.mapHomotopyCategorySingleFunctor` in degree `n`
is the image of that of `HomologicalComplex.singleMapHomologicalComplex`. -/
theorem mapHomotopyCategorySingleFunctor_hom_app_eq (n : ℤ) (M : C₁) :
    (T.mapHomotopyCategorySingleFunctor n).hom.app M =
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).hom.app M) := by
  have h1 : (HomotopyCategory.singleFunctorPostcompQuotientIso C₁ n).hom.app M = 𝟙 _ := rfl
  have h2 : (T.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
      ((CochainComplex.singleFunctor C₁ n).obj M) = 𝟙 _ := rfl
  have h3 : (HomotopyCategory.singleFunctorPostcompQuotientIso C₂ n).inv.app (T.obj M)
      = 𝟙 _ := rfl
  dsimp only [Functor.mapHomotopyCategorySingleFunctor]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Iso.symm_hom, h1, h2, h3]
  change (T.mapHomotopyCategory (ComplexShape.up ℤ)).map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).hom.app M) ≫ 𝟙 _ ≫ 𝟙 _ = _
  refine Eq.trans (congrArg (fun g ↦ g ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
    (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
      ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).hom.app M) ≫ 𝟙 _ ≫ 𝟙 _)
    ((T.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _)) ?_
  simp only [Category.comp_id, Category.id_comp]

end Generic

section Single

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The identification `homologySingleIso N d` of `Hᵈ` of the single object `N[-d]` of the
derived category is the component at `N` of `DerivedCategory.singleFunctorCompHomologyFunctorIso`.
-/
theorem homologySingleIso_hom (N : C) (d : ℤ) :
    (homologySingleIso N d).hom =
      (singleFunctorCompHomologyFunctorIso C d).hom.app N :=
  (DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app N d).symm

end Single

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
