/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherentDerivedSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedPullbackSquare
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import SchemeTheory.CohomologyOfSchemes.TruncationTowerAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived pullback and direct image for schemes and for the algebraic spaces they represent

Let `g : T' ⟶ T` be a morphism of schemes and `f` the morphism of algebraic spaces it represents.
Under the equivalences of the categories `D_QCoh` of a scheme and of its algebraic space, `Lg^*`
corresponds to `Lf^*`, and `Rg_*` to `Rf_*` if `f` is quasi-compact and quasi-separated.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedCategoryModelEquiv`: the categories `D_QCoh` of a scheme in the
  standard and in the locally small model of the derived category are equivalent.
* `AlgebraicGeometry.Space.representedDualityQuasicoherentDerivedEquivalence`: the equivalence
  between the scheme and the algebraic space, in the locally small model.
* `AlgebraicGeometry.Space.representedQuasicoherentDerivedPullbackIso`: the square for pullbacks.
* `AlgebraicGeometry.Space.representedQuasicoherentDerivedPushforwardIso`: the square for direct
  images.

## Implementation notes

The functors for schemes are defined in the locally small model of the derived category, and the
morphism `ε` of ringed topoi in the standard one. A part of the file compares the two.

## References

* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom

universe u

namespace DCAG.DerivedModel

universe v w

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The equivalence of the standard and the locally small model of `D(𝒪_X)` commutes with
cohomology. -/
def grothendieckModelEquivHomologyIso (n : ℤ) :
    (DCAG.Injectives.grothendieckModelEquiv.{w} C).functor ⋙
        @DerivedCategory.homologyFunctor C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) n ≅
      @DerivedCategory.homologyFunctor C _ _ (HasDerivedCategory.standard C) n :=
  letI := HasDerivedCategory.standard C
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      ((DCAG.Injectives.grothendieckModelEquiv.{w} C).functor ⋙
        @DerivedCategory.homologyFunctor C _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      @DerivedCategory.homologyFunctorFactors C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) n⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      (DerivedCategory.homologyFunctor C n) :=
    ⟨DerivedCategory.homologyFunctorFactors C n⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) _ _ (Iso.refl _)

end DCAG.DerivedModel

namespace DCAG.Duality

/-- The categories `D_QCoh(𝒪_X)` in the standard and in the locally small model are equivalent. -/
def quasiCoherentDerivedCategoryModelEquiv (X : AlgebraicGeometry.Scheme.{u}) :
    @quasiCoherentDerivedCategory X (HasDerivedCategory.standard X.Modules) ≌
      quasiCoherentDerivedCategory X :=
  haveI : (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
    ⟨fun e hE n => (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor X.Modules n).mapIso e) (hE n)⟩
  (DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).congrFullSubcategory (by
    ext E
    exact ⟨fun h n => (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((DCAG.DerivedModel.grothendieckModelEquivHomologyIso X.Modules n).app E) (h n),
      fun h n => (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((DCAG.DerivedModel.grothendieckModelEquivHomologyIso X.Modules n).app E).symm
          (h n)⟩)

end DCAG.Duality

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived pullback along the morphism of Zariski ringed topoi of a morphism of schemes exists.
-/
instance hasLeftDerivedFunctor_pullbackOnHomotopy_zariskiRingedToposHom :
    (pullbackOnHomotopy (X := X.zariskiRingedTopos) (Y := Y.zariskiRingedTopos)
      f.zariskiRingedToposHom).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y.zariskiRingedTopos)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy (X := X.zariskiRingedTopos) (Y := Y.zariskiRingedTopos)
    f.zariskiRingedToposHom

/-- The pullback of modules along the morphism of Zariski ringed topoi of `f` is that along the
morphism of ringed spaces. -/
def zariskiPullbackModulesIsoModulePullback :
    f.zariskiRingedToposHom.toModulesHom.pullbackModules ≅
      RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom :=
  f.zariskiPullbackModulesIsoSchemeModules

/-- The pullback of complexes along the morphism of Zariski ringed topoi of `f` is that along the
morphism of ringed spaces. -/
def zariskiPullbackOnHomotopyIso :
    pullbackOnHomotopy (X := X.zariskiRingedTopos) (Y := Y.zariskiRingedTopos)
        f.zariskiRingedToposHom ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f.toLRSHom.toShHom :=
  Functor.isoWhiskerRight (@DCAG.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
    (RingedToposHom.pullbackModules_additive f.zariskiRingedToposHom)
    (RingedSpaceModuleAdjunction.modulePullback_additive f.toLRSHom.toShHom)
    f.zariskiPullbackModulesIsoModulePullback (ComplexShape.up ℤ)) DerivedCategory.Qh

omit f in
/-- The functor from complexes of modules on the Zariski ringed topos of `Y` to `D(𝒪_Y)` is a
localization. -/
theorem isLocalization_zariskiQh (Y : Scheme.{u}) :
    (@DerivedCategory.Qh (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.zariskiRingedTopos.J)
          Y.zariskiRingedTopos.O))) _ _
        (HasDerivedCategory.standard _)).IsLocalization
      (quasiIsoTarget (Y := Y.zariskiRingedTopos)) :=
  inferInstance

/-- The derived pullback along the morphism of ringed spaces of `f` is a left derived functor of the
pullback of complexes on Zariski ringed topoi. -/
theorem isLeftDerivedFunctor_derivedPullback_zariski :
    @Functor.IsLeftDerivedFunctor _ _ _ _ _ _
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom) _
      (@DerivedCategory.Qh (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.zariskiRingedTopos.J)
          Y.zariskiRingedTopos.O))) _ _
        (HasDerivedCategory.standard _))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        f.toLRSHom.toShHom) (quasiIsoTarget (Y := Y.zariskiRingedTopos))
      (isLocalization_zariskiQh Y) :=
  have h : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      f.toLRSHom.toShHom).IsLeftDerivedFunctor
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        f.toLRSHom.toShHom) (HomotopyCategory.quasiIso
          (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) (ComplexShape.up ℤ)) :=
    inferInstance
  @Functor.IsLeftDerivedFunctor.mk _ _ _ _ _ _ _ _ _ _ _ (isLocalization_zariskiQh Y) h.1

/-- The derived pullback along the morphism of Zariski ringed topoi of `f` is that along the
morphism of ringed spaces. -/
def zariskiDerivedPullbackIso :
    derivedPullback (X := X.zariskiRingedTopos) (Y := Y.zariskiRingedTopos)
        f.zariskiRingedToposHom ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom :=
  @Functor.leftDerivedNatIso _ _ _ _ _ _ _ _ _ _ _
    (derivedPullbackComparison (X := X.zariskiRingedTopos) (Y := Y.zariskiRingedTopos)
        f.zariskiRingedToposHom)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
      f.toLRSHom.toShHom)
    (quasiIsoTarget (Y := Y.zariskiRingedTopos)) (isLocalization_zariskiQh Y)
    (isLeftDerivedFunctor_derivedPullback_zariski f) inferInstance (zariskiPullbackOnHomotopyIso f)

/-- The derived pullback along the morphism of Zariski ringed topoi of `f`, in the standard model,
is `Lf^*` in the locally small model. -/
def zariskiDerivedPullbackModelIso :
    derivedPullback (X := X.zariskiRingedTopos) (Y := Y.zariskiRingedTopos)
        f.zariskiRingedToposHom ⋙ (DCAG.DerivedModel.schemeModulesComparison X).functor ≅
      (DCAG.DerivedModel.schemeModulesComparison Y).functor ⋙
        DCAG.Duality.derivedPullback f :=
  Functor.isoWhiskerRight (zariskiDerivedPullbackIso f) _ ≪≫
    DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom

/-- The direct image of modules along the morphism of Zariski ringed topoi of `f` is that along the
morphism of ringed spaces. -/
def zariskiPushforwardModulesIsoModulePushforward :
    f.zariskiRingedToposHom.pushforwardModules ≅
      RingedSpaceModuleAdjunction.modulePushforward f.toLRSHom.toShHom :=
  f.zariskiPushforwardModulesIsoSchemeModules

/-- The direct image of complexes along the morphism of Zariski ringed topoi of `f` is that along
the morphism of ringed spaces. -/
def zariskiPushforwardOnHomotopyIso :
    DCAG.Cohomology.DerivedPushforward.pushforwardOnHomotopy (X := X.zariskiRingedTopos)
        (Y := Y.zariskiRingedTopos) f.zariskiRingedToposHom ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pushforwardToDerivedCategory
        f.toLRSHom.toShHom :=
  Functor.isoWhiskerRight (@DCAG.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
    (RingedToposHom.pushforwardModules_additive f.zariskiRingedToposHom)
    (RingedSpaceModuleAdjunction.modulePushforward_additive f.toLRSHom.toShHom)
    f.zariskiPushforwardModulesIsoModulePushforward (ComplexShape.up ℤ)) DerivedCategory.Qh

omit f in
/-- The functor from complexes of modules on the Zariski ringed topos of `X` to `D(𝒪_X)` is a
localization at the quasi-isomorphisms of complexes on the ringed space. -/
theorem isLocalization_zariskiQh_source (X : Scheme.{u}) :
    (@DerivedCategory.Qh (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.zariskiRingedTopos.J)
          X.zariskiRingedTopos.O))) _ _
        (HasDerivedCategory.standard _)).IsLocalization
      (DCAG.Cohomology.DerivedPushforward.sourceQuasiIso X.zariskiRingedTopos) :=
  inferInstance

/-- The derived direct image along the morphism of ringed spaces of `f` is a right derived functor
of the direct image of complexes on Zariski ringed topoi. -/
theorem isRightDerivedFunctor_derivedPushforward_zariski :
    @Functor.IsRightDerivedFunctor _ _ _ _ _ _
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom) _
      (@DerivedCategory.Qh (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.zariskiRingedTopos.J)
          X.zariskiRingedTopos.O))) _ _
        (HasDerivedCategory.standard _))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
        f.toLRSHom.toShHom)
      (DCAG.Cohomology.DerivedPushforward.sourceQuasiIso X.zariskiRingedTopos)
      (isLocalization_zariskiQh_source X) :=
  have h : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
      f.toLRSHom.toShHom).IsRightDerivedFunctor
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
        f.toLRSHom.toShHom) (HomotopyCategory.quasiIso
          (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (ComplexShape.up ℤ)) :=
    inferInstance
  @Functor.IsRightDerivedFunctor.mk _ _ _ _ _ _ _ _ _ _ _ (isLocalization_zariskiQh_source X) h.1

/-- The derived direct image along the morphism of Zariski ringed topoi of `f` is that along the
morphism of ringed spaces. -/
def zariskiDerivedPushforwardIso :
    DCAG.Cohomology.DerivedPushforward.derivedPushforward (X := X.zariskiRingedTopos)
        (Y := Y.zariskiRingedTopos) f.zariskiRingedToposHom ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom :=
  @Functor.rightDerivedNatIso _ _ _ _ _ _ _ _ _ _ _
    ((DCAG.Cohomology.DerivedPushforward.pushforwardOnHomotopy (X := X.zariskiRingedTopos)
        (Y := Y.zariskiRingedTopos) f.zariskiRingedToposHom).totalRightDerivedUnit
        DerivedCategory.Qh
        (DCAG.Cohomology.DerivedPushforward.sourceQuasiIso X.zariskiRingedTopos))
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
      f.toLRSHom.toShHom)
    (DCAG.Cohomology.DerivedPushforward.sourceQuasiIso X.zariskiRingedTopos)
    (isLocalization_zariskiQh_source X) inferInstance
    (isRightDerivedFunctor_derivedPushforward_zariski f) (zariskiPushforwardOnHomotopyIso f)

/-- The derived direct image along the morphism of Zariski ringed topoi of `f`, in the standard
model, is `Rf_*` in the locally small model. -/
def zariskiDerivedPushforwardModelIso :
    DCAG.Cohomology.DerivedPushforward.derivedPushforward (X := X.zariskiRingedTopos)
        (Y := Y.zariskiRingedTopos) f.zariskiRingedToposHom ⋙
        (DCAG.DerivedModel.schemeModulesComparison Y).functor ≅
      (DCAG.DerivedModel.schemeModulesComparison X).functor ⋙
        @DCAG.Duality.derivedPushforward X Y f (Scheme.Modules.hasDerivedCategory X)
          (Scheme.Modules.hasDerivedCategory Y) :=
  Functor.isoWhiskerRight (zariskiDerivedPushforwardIso f) _ ≪≫
    DCAG.DerivedModel.derivedPushforwardModelIso f.toLRSHom.toShHom

end

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The categories `D_QCoh` of a scheme, in the locally small model, and of the algebraic space it
represents are equivalent. -/
def representedDualityQuasicoherentDerivedEquivalence (T : BigFppfOver B S hS) :
    DCAG.Duality.quasiCoherentDerivedCategory
        (representedScheme B S hS T) ≌
      QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace T).1
        (representedSpace T).2 :=
  (DCAG.Duality.quasiCoherentDerivedCategoryModelEquiv
      (representedScheme B S hS T)).symm.trans
    (representedZariskiQuasicoherentDerivedEquivalence B S hS T)

variable {B S hS} {T' T : BigFppfOver B S hS} (g : T' ⟶ T)

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- For `D` of a scheme in the locally small model, `Lε^*` followed by `Lf^*` is `Lg^*` followed by
`Lε^*`. -/
def representedDerivedPullbackSquareIso :
    (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T)).inverse ⋙
        representedZariskiDerivedPullback B S hS T ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ≅
      DCAG.Duality.derivedPullback (B.inclusion.map g.left) ⋙
        (DCAG.DerivedModel.schemeModulesComparison
          (representedScheme B S hS T')).inverse ⋙
        representedZariskiDerivedPullback B S hS T' :=
  Functor.isoWhiskerLeft _ (representedZariskiToposDerivedPullbackCompIso B S hS g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((CatCommSq.hInv
      (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T))
      (derivedPullback
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom)
      (DCAG.Duality.derivedPullback (B.inclusion.map g.left))
      (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T'))
      ⟨((B.inclusion.map g.left).zariskiDerivedPullbackModelIso).symm⟩).iso) _ ≪≫
    Functor.associator _ _ _

/-- The functor `Lε^*` followed by `Rf_*` and `Rε_*` is `Lε^*` followed by `Rε_*` and `Rg_*`. -/
def representedDerivedPushforwardSquareIso :
    representedZariskiDerivedPullback B S hS T' ⋙
        derivedModulePushforward B S hS (representedSpaceMap B S hS g) ⋙
        representedZariskiDerivedPushforward B S hS T ≅
      representedZariskiDerivedPullback B S hS T' ⋙ representedZariskiDerivedPushforward B S hS T' ⋙
        DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom :=
  Functor.isoWhiskerLeft _ (representedZariskiToposDerivedPushforwardCompIso B S hS g)

/-- The functor `Rg_*` in the locally small model is the derived direct image along the morphism of
Zariski ringed topoi in the standard model. -/
def representedDerivedPushforwardModelIso :
    (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T')).inverse ⋙
        DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom ⋙
        (DCAG.DerivedModel.schemeModulesComparison
          (representedScheme B S hS T)).functor ≅
      @DCAG.Duality.derivedPushforward _ _ (B.inclusion.map g.left)
        (Scheme.Modules.hasDerivedCategory _) (Scheme.Modules.hasDerivedCategory _) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((CatCommSq.hInv
      (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T'))
      (DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom)
      (@DCAG.Duality.derivedPushforward _ _ (B.inclusion.map g.left)
        (Scheme.Modules.hasDerivedCategory _) (Scheme.Modules.hasDerivedCategory _))
      (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T))
      ⟨((B.inclusion.map g.left).zariskiDerivedPushforwardModelIso).symm⟩).iso) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (DCAG.DerivedModel.schemeModulesComparison
        (representedScheme B S hS T)).counitIso ≪≫
    Functor.rightUnitor _

end

/-- The equivalence `representedDualityQuasicoherentDerivedEquivalence` is the restriction of `Lε^*`
to `D_QCoh`. -/
def representedQuasicoherentDerivedEquivalenceFunctorCompιIso (U : BigFppfOver B S hS) :
    (representedDualityQuasicoherentDerivedEquivalence B S hS U).functor ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙
        (DCAG.DerivedModel.schemeModulesComparison
          (representedScheme B S hS U)).inverse ⋙
        representedZariskiDerivedPullback B S hS U :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (ObjectProperty.liftCompιIso _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ _) _ ≪≫
    Functor.associator _ _ _

/-- Let `g` be a morphism of schemes and `f` the morphism of algebraic spaces it represents. Then
`Lg^*` and `Lf^*` on `D_QCoh` correspond under the equivalences of the categories `D_QCoh`. -/
def representedQuasicoherentDerivedPullbackIso :
    DCAG.Duality.quasiCoherentDerivedPullback' (B.inclusion.map g.left) ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ⋙
        quasicoherentDerivedModulePullback (representedSpaceMap B S hS g) :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (representedQuasicoherentDerivedEquivalenceFunctorCompιIso T') ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (representedDerivedPullbackSquareIso g).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (representedQuasicoherentDerivedEquivalenceFunctorCompιIso T).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (quasicoherentDerivedModulePullbackCompιIso
        (representedSpaceMap B S hS g)).symm ≪≫
      (Functor.associator _ _ _).symm)

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- The functor `Lε^*` on `D_QCoh` is the restriction of `Lε^*`. -/
def representedZariskiQuasicoherentDerivedPullbackCompιIso (U : BigFppfOver B S hS) :
    representedZariskiQuasicoherentDerivedPullback B S hS U ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ representedZariskiDerivedPullback B S hS U :=
  ObjectProperty.liftCompιIso _ _ _

/-- The functor `Rε_*` on `D_QCoh` is the restriction of `Rε_*`. -/
def representedZariskiQuasicoherentDerivedPushforwardCompιIso (U : BigFppfOver B S hS) :
    representedZariskiQuasicoherentDerivedPushforward B S hS U ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ representedZariskiDerivedPushforward B S hS U :=
  ObjectProperty.liftCompιIso _ _ _

/-- On `D_QCoh` of a scheme, `Lε^*` followed by `Rε_*` is the identity. -/
def representedZariskiQuasicoherentUnitIso (U : BigFppfOver B S hS) :
    (ObjectProperty.ι _ :
        DCAG.Duality.quasiCoherentDerivedCategory
          (representedScheme B S hS U) ⥤ _) ⋙
        representedZariskiDerivedPullback B S hS U ⋙ representedZariskiDerivedPushforward B S hS U ≅
      ObjectProperty.ι _ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (representedZariskiQuasicoherentDerivedPullbackCompιIso U).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (representedZariskiQuasicoherentDerivedEquivalence B S hS U).functor
      (representedZariskiQuasicoherentDerivedPushforwardCompιIso U).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (representedZariskiQuasicoherentDerivedEquivalence B S hS U).unitIso.symm _ ≪≫
    Functor.leftUnitor _

variable (hfqc : IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom)
  (hfqs : IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom)

/-- On `D_QCoh` in the standard model, the derived direct image of `g` is `Lε^*` followed by `Rf_*`
and `Rε_*`. -/
def representedZariskiQuasicoherentDerivedPushforwardSquareIso :
    (ObjectProperty.ι _ :
        DCAG.Duality.quasiCoherentDerivedCategory
          (representedScheme B S hS T') ⥤ _) ⋙
        DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom ≅
      ((representedZariskiQuasicoherentDerivedEquivalence B S hS T').functor ⋙
        quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs ⋙
        (representedZariskiQuasicoherentDerivedEquivalence B S hS T).inverse) ⋙
        ObjectProperty.ι _ :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (representedZariskiQuasicoherentUnitIso T').symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (representedDerivedPushforwardSquareIso g).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (representedZariskiQuasicoherentDerivedPullbackCompιIso T').symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (quasicoherentDerivedPushforwardCompιIso B S hS
        (representedSpaceMap B S hS g) hfqc hfqs).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (representedZariskiQuasicoherentDerivedPushforwardCompιIso T).symm) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm

end

end AlgebraicGeometry.Space

namespace DCAG.Duality

/-- The equivalence of the models on `D_QCoh` is the restriction of that on `D(𝒪_X)`. -/
def quasiCoherentDerivedCategoryModelEquivFunctorCompιIso (X : AlgebraicGeometry.Scheme.{u}) :
    (quasiCoherentDerivedCategoryModelEquiv X).functor ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ (DCAG.DerivedModel.schemeModulesComparison X).functor :=
  ObjectProperty.liftCompιIso _ _ _

/-- The inverse of the equivalence of the models on `D_QCoh` is the restriction of that on `D(𝒪_X)`.
-/
def quasiCoherentDerivedCategoryModelEquivInverseCompιIso (X : AlgebraicGeometry.Scheme.{u}) :
    (quasiCoherentDerivedCategoryModelEquiv X).inverse ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ (DCAG.DerivedModel.schemeModulesComparison X).inverse :=
  ObjectProperty.liftCompιIso _ _ _

end DCAG.Duality

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T' T : BigFppfOver B S hS}
  (g : T' ⟶ T)

variable (hfqc : IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom)
  (hfqs : IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom)

/-- The functor `Rg_*` on `D_QCoh` in the locally small model is the derived direct image in the
standard model. -/
def representedQuasicoherentDerivedPushforwardModelIso :
    (ObjectProperty.ι _ :
        DCAG.Duality.quasiCoherentDerivedCategory
          (representedScheme B S hS T') ⥤ _) ⋙
        DCAG.Duality.derivedPushforward (B.inclusion.map g.left) ≅
      (DCAG.Duality.quasiCoherentDerivedCategoryModelEquiv
          (representedScheme B S hS T')).inverse ⋙
        (ObjectProperty.ι _ ⋙
          DCAG.Cohomology.DerivedPushforward.derivedPushforward
            (X := (representedScheme B S hS T').zariskiRingedTopos)
            (Y := (representedScheme B S hS T).zariskiRingedTopos)
            (B.inclusion.map g.left).zariskiRingedToposHom) ⋙
        (DCAG.DerivedModel.schemeModulesComparison
          (representedScheme B S hS T)).functor :=
  Functor.isoWhiskerLeft _ (representedDerivedPushforwardModelIso g).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DCAG.Duality.quasiCoherentDerivedCategoryModelEquivInverseCompιIso
        (representedScheme B S hS T')).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm

/-- On `D_QCoh` in the locally small model, `Rg_*` is the functor that corresponds to `Rf_*` under
the equivalences. -/
def representedQuasicoherentDerivedPushforwardSquareIso :
    (ObjectProperty.ι _ :
        DCAG.Duality.quasiCoherentDerivedCategory
          (representedScheme B S hS T') ⥤ _) ⋙
        DCAG.Duality.derivedPushforward (B.inclusion.map g.left) ≅
      ((representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ⋙
        quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T).inverse) ⋙
        ObjectProperty.ι _ :=
  representedQuasicoherentDerivedPushforwardModelIso g ≪≫
    Functor.isoWhiskerLeft
      (DCAG.Duality.quasiCoherentDerivedCategoryModelEquiv
        (representedScheme B S hS T')).inverse
      (Functor.isoWhiskerRight
          (representedZariskiQuasicoherentDerivedPushforwardSquareIso g hfqc hfqs)
          (DCAG.DerivedModel.schemeModulesComparison
            (representedScheme B S hS T)).functor ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft
          ((representedZariskiQuasicoherentDerivedEquivalence B S hS T').functor ⋙
            quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs ⋙
            (representedZariskiQuasicoherentDerivedEquivalence B S hS T).inverse)
          (DCAG.Duality.quasiCoherentDerivedCategoryModelEquivFunctorCompιIso
            (representedScheme B S hS T)).symm)

include hfqc hfqs in
/-- Let the morphism of algebraic spaces represented by `g` be quasi-compact and quasi-separated.
Then `Rg_*` maps complexes with quasi-coherent cohomology to such complexes. -/
theorem isQuasicoherent_homology_derivedPushforward_representedSchemeMap
    (K : DCAG.Duality.quasiCoherentDerivedCategory
      (representedScheme B S hS T')) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (AlgebraicGeometry.Scheme.Modules
        (representedScheme B S hS T)) i).obj
      ((DCAG.Duality.derivedPushforward (B.inclusion.map g.left)).obj K.obj)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent _).prop_of_iso
    ((DerivedCategory.homologyFunctor (AlgebraicGeometry.Scheme.Modules
        (representedScheme B S hS T)) i).mapIso
      ((representedQuasicoherentDerivedPushforwardSquareIso g hfqc hfqs).app K).symm)
    ((((representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ⋙
        quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T).inverse).obj K).property i)

/-- Every functor on `D_QCoh` that is the restriction of `Rg_*` corresponds to `Rf_*` under the
equivalences. -/
def representedQuasicoherentDerivedPushforwardIsoOfCompιIso
    (F : DCAG.Duality.quasiCoherentDerivedCategory
        (representedScheme B S hS T') ⥤
      DCAG.Duality.quasiCoherentDerivedCategory
        (representedScheme B S hS T))
    (e : F ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ DCAG.Duality.derivedPushforward (B.inclusion.map g.left)) :
    F ⋙ (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ⋙
        quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs :=
  Functor.isoWhiskerRight (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
      (e ≪≫ representedQuasicoherentDerivedPushforwardSquareIso g hfqc hfqs)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (representedDualityQuasicoherentDerivedEquivalence B S hS T).counitIso ≪≫
      Functor.rightUnitor _)

/-- Let `g` be a morphism of schemes such that the morphism `f` of algebraic spaces it represents is
quasi-compact and quasi-separated. Then `Rg_*` and `Rf_*` on `D_QCoh` correspond under the
equivalences of the categories `D_QCoh`. -/
def representedQuasicoherentDerivedPushforwardIso :
    DCAG.Duality.quasiCoherentDerivedPushforward (B.inclusion.map g.left)
        (isQuasicoherent_homology_derivedPushforward_representedSchemeMap g hfqc hfqs) ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ⋙
        quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs :=
  representedQuasicoherentDerivedPushforwardIsoOfCompιIso g hfqc hfqs _
    (ObjectProperty.liftCompιIso _ _ _)

end AlgebraicGeometry.Space
