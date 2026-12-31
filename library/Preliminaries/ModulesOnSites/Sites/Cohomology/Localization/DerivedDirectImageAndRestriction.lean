/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/DerivedDirectImageAndRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.Tags.StacksAttribute

/-!
# Derived functors of exact functors and of compositions
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

namespace DCAG.Cohomology.Localization

universe u v w u₁ u₂ u₃ v₁ v₂ v₃ wA wB wC

section Exact

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{v} A] [HasDerivedCategory.{v} B]

/-- An exact functor is its own right derived functor. -/
theorem isIso_of_isRightDerivedFunctor_of_exact (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    IsIso α := by
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let _ : F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv W :=
    Functor.isRightDerivedFunctor_of_inverts W F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  have he : F.mapDerivedCategoryFactorsh.inv ≫
      (Functor.isoWhiskerLeft DerivedCategory.Qh
        (Functor.rightDerivedUnique F.mapDerivedCategory RF
          F.mapDerivedCategoryFactorsh.inv α W)).hom = α := by
    simp
  rw [← he]
  infer_instance

end Exact

section Composite

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{wA} A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{wB} B] {C : Type u₃} [Category.{v₃} C] [Abelian C]
  [HasDerivedCategory.{wC} C]

/-- The composition of two right derived functors is that of the composition, if the second is
computed on the images of K-injective complexes. -/
theorem isRightDerivedFunctor_comp_of_kInjectives
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B) (RG : DerivedCategory B ⥤ DerivedCategory C)
    (αF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    (αG : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RG)
    (hF : ∀ (I : CochainComplex A ℤ) [I.IsKInjective],
      IsIso (αF.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))
    (hG : ∀ (I : CochainComplex A ℤ) [I.IsKInjective],
      IsIso (αG.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))) :
    (RF ⋙ RG).IsRightDerivedFunctor
      (Functor.whiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ)) αG ≫
        Functor.whiskerRight αF RG)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  apply DCAG.Cohomology.Localization.rightDerived_of_kInjectives
  intro I hI
  have _ := hF I
  have _ := hG I
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

end Composite

section RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y) (V : Y.C)

/-- The localization of a morphism of ringed sites is continuous. -/
local instance isContinuous_overPost :
    (Over.post (X := V) f.u).IsContinuous (Y.J.over V) (X.J.over (f.u.obj V)) :=
  (f.localized V).isContinuous

end RingedSite

end DCAG.Cohomology.Localization
