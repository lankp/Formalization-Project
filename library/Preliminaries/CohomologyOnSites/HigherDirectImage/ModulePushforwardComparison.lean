/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModulePushforwardComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOnSites.DerivedSections.RightDerivedSectionsEssentiallySmall
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.CohomologyOnSites.ObjectSections.DerivedSectionsVanishing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.LongExactSequence
public import Preliminaries.CohomologyOnSites.HigherDirectImage.ModuleSheafInjectiveVanishing
public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Higher direct images of a sheaf of modules and of its abelian sheaf

Let `u : D ⥤ C` be a continuous functor of small sites, `O_C` and `O_D` sheaves of rings on them,
and `φ : O_D ⟶ f_* O_C` a morphism of sheaves of rings. Let `M` be a sheaf of `O_C`-modules. The
abelian sheaf of `R^p f_* M` is the higher direct image of the abelian sheaf of `M`.

Both are the right derived functors of `M ↦ f_* M` with values in abelian sheaves. For the second
one this holds since both are universal `δ`-functors, by the vanishing of `R^p f_*` on the abelian
sheaf of an injective sheaf of modules.

## Main definitions

* `DCAG.Cohomology.SiteModulePushforward.pushforwardCompToSheafIso`: the isomorphism in degree zero.
* `DCAG.Cohomology.SiteModulePushforward.deltaIso`: the isomorphism of `δ`-functors.
* `DCAG.Cohomology.SiteModulePushforward.rightDerivedPushforwardToSheafIso`: the isomorphism of
  higher direct images.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 010U](https://stacks.math.columbia.edu/tag/010U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.SiteModulePushforward

universe u

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
  (J : GrothendieckTopology D) (K : GrothendieckTopology C)
  (u : D ⥤ C) [u.IsContinuous J K]
  (OC : Sheaf K RingCat.{u}) (OD : Sheaf J RingCat.{u})
  (φ : OD ⟶ (u.sheafPushforwardContinuous RingCat.{u} J K).obj OC)

/-- The abelian sheaf of `f_* M` is the direct image of the abelian sheaf of `M`. -/
@[sga "4 IV 11.2.3" "special case", sga "4 IV 13.2.3" "partial"]
def pushforwardCompToSheafIso :
    SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.toSheaf.{u} OD ≅
      SheafOfModules.toSheaf.{u} OC ⋙ u.sheafPushforwardContinuous AddCommGrpCat.{u} J K :=
  Iso.refl _

/-- The higher direct images of the abelian sheaf of `M`, as a `δ`-functor in the sheaf of modules
`M`. -/
@[sga "4 XII 3.1" "special case"]
def toSheafDelta : DeltaFunctor (SheafOfModules.{u} OC) (Sheaf J AddCommGrpCat.{u}) :=
  (DCAG.Cohomology.HigherDirectImageDelta.higherDirectImageDeltaFunctor J K
    AddCommGrpCat.{u} u).precomp (SheafOfModules.toSheaf.{u} OC)

/-- The `δ`-functor `toSheafDelta` in degree `p`. -/
@[simp]
theorem toSheafDelta_functor (p : ℕ) :
    (toSheafDelta J K u OC).functor p = SheafOfModules.toSheaf.{u} OC ⋙
      (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerived p :=
  rfl

/-- The right derived functors of the functor that maps `M` to the direct image of its abelian
sheaf, as a `δ`-functor. -/
def compositeDelta : DeltaFunctor (SheafOfModules.{u} OC) (Sheaf J AddCommGrpCat.{u}) :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (SheafOfModules.toSheaf.{u} OC ⋙ u.sheafPushforwardContinuous AddCommGrpCat.{u} J K)

/-- The `δ`-functor `compositeDelta` in degree `p`. -/
@[simp]
theorem compositeDelta_functor (p : ℕ) :
    (compositeDelta J K u OC).functor p = (SheafOfModules.toSheaf.{u} OC ⋙
      u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerived p :=
  rfl

/-- The `δ`-functor `toSheafDelta` is universal. -/
theorem isUniversal_toSheafDelta : (toSheafDelta J K u OC).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun q I _ ↦
    DCAG.Cohomology.ModuleInjectiveHigherDirectImage.isZero_higherDirectImage_toSheaf_succ
      J K u OC I q

/-- The `δ`-functor `compositeDelta` is universal. -/
theorem isUniversal_compositeDelta : (compositeDelta J K u OC).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun q I _ ↦
    Functor.isZero_rightDerived_obj_injective_succ _ q I

/-- The `δ`-functors `toSheafDelta` and `compositeDelta` agree in degree zero. -/
def deltaZeroIso : (toSheafDelta J K u OC).functor 0 ≅ (compositeDelta J K u OC).functor 0 :=
  Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u} OC)
      (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerivedZeroIsoSelf ≪≫
    (SheafOfModules.toSheaf.{u} OC ⋙
      u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerivedZeroIsoSelf.symm

/-- The `δ`-functors `toSheafDelta` and `compositeDelta` are isomorphic. -/
def deltaIso : toSheafDelta J K u OC ≅ compositeDelta J K u OC :=
  have := isUniversal_toSheafDelta J K u OC
  have := isUniversal_compositeDelta J K u OC
  DeltaFunctor.IsUniversal.isoOfIso (deltaZeroIso J K u OC)

/-- The higher direct images of the abelian sheaf of `M` are the right derived functors of the
functor that maps `M` to the direct image of its abelian sheaf. -/
def toSheafCompRightDerivedIso (p : ℕ) :
    SheafOfModules.toSheaf.{u} OC ⋙
        (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerived p ≅
      (SheafOfModules.toSheaf.{u} OC ⋙
        u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerived p :=
  CategoryTheory.DeltaFunctor.appIso (deltaIso J K u OC) p

/-- The abelian sheaf of `R^p f_* M` is the higher direct image of the abelian sheaf of `M`,
naturally in `M`. -/
@[ega "0 12.2.1" "partial"]
def rightDerivedPushforwardToSheafIso (p : ℕ) :
    (SheafOfModules.pushforward.{u} φ).rightDerived p ⋙ SheafOfModules.toSheaf.{u} OD ≅
      SheafOfModules.toSheaf.{u} OC ⋙
        (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerived p :=
  DCAG.Cohomology.ModuleComparison.rightDerivedCompIso
      (SheafOfModules.pushforward.{u} φ) (SheafOfModules.toSheaf.{u} OD)
      (SheafOfModules.toSheaf.{u} OC ⋙ u.sheafPushforwardContinuous AddCommGrpCat.{u} J K)
      (pushforwardCompToSheafIso J K u OC OD φ) p ≪≫
    (toSheafCompRightDerivedIso J K u OC p).symm

end DCAG.Cohomology.SiteModulePushforward

end
