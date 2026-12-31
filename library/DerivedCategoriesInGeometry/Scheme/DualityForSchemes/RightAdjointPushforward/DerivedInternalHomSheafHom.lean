/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/DerivedInternalHomSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulExtComputation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ConstructedDerivedAdjunction
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFromSingle
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimits
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.HomIntoCoextension
public import SchemeTheory.MorphismsOfSchemes.Duality.RightAdjointPushforward.AffineSections
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk

/-!
# The functor `R ℰom(f₊ 𝒪_Y, -)` as a derived internal Hom

Let `f : Y ⟶ X` be a morphism of schemes.  The right derived functor of `ℰom(f₊ 𝒪_Y, -)`, with
values in `𝒪_X`-modules, takes at `K` the value `R 𝓗om_{𝒪_X}(f₊ 𝒪_Y, K)` of the derived internal Hom
of `D(𝒪_X)`.  For a K-injective complex both are computed termwise, and the complexes agree.

## Main definitions

* `RingedSpaceModuleAdjunction.homSheafIsoSheafCoextendScalars`: the functor `ℰom_𝒪(𝒪', -)` is
  coextension of scalars.
* `AlgebraicGeometry.homSheafCompRestrictScalarsComplexIso`: the isomorphism of `ℰom(f₊ 𝒪_Y, I)`,
  taken termwise, with the internal Hom complex out of `f₊ 𝒪_Y`.
* `AlgebraicGeometry.derivedInternalHomPushforwardObjIso`: the isomorphism
  `R ℰom_{𝒪_X}(f₊ 𝒪_Y, K) ≅ R 𝓗om_{𝒪_X}(f₊ 𝒪_Y, K)`.

## References

* [Stacks Project, Tag 0996](https://stacks.math.columbia.edu/tag/0996)
* [Stacks Project, Tag 0A6F](https://stacks.math.columbia.edu/tag/0A6F)
* [Stacks Project, Tag 0BUZ](https://stacks.math.columbia.edu/tag/0BUZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

universe u

/-- The functor `ℰom_𝒪(𝒪', -)` is coextension of scalars along `𝒪 ⟶ 𝒪'`.  See also
[Stacks, Tag 0A6F]. -/
def RingedSpaceModuleAdjunction.homSheafIsoSheafCoextendScalars {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {O O' : Sheaf J RingCat.{u}} (φ : O ⟶ O') :
    RingedSpaceModuleAdjunction.homSheaf φ ≅
      DCAG.SheafOfModules.CoextendScalars.coextendScalars.{u} φ :=
  Adjunction.rightAdjointUniq (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction φ)
    (DCAG.SheafOfModules.CoextendScalars.restrictScalarsCoextendScalarsAdjunction φ)

namespace AlgebraicGeometry.RingedSite

variable (Z : RingedSite.{u, u, u}) (O' : Sheaf Z.J CommRingCat.{u}) (φ₀ : Z.O ⟶ O')

/-- The functor `ℰom_𝒪(𝒪', -)` followed by restriction of scalars is additive. -/
theorem homSheaf_comp_coeffRestrict_additive :
    (RingedSpaceModuleAdjunction.homSheaf (coeffHom Z O' φ₀) ⋙ coeffRestrict Z O' φ₀).Additive :=
  let := (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction
    (coeffHom Z O' φ₀)).right_adjoint_additive
  inferInstance

/-- The functor `ℰom_𝒪(𝒪', -)` followed by restriction of scalars, taken termwise on a complex, is
coextension of scalars followed by restriction of scalars. -/
def homSheafCoeffComplexIso
    (I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) ℤ) :
    letI := homSheaf_comp_coeffRestrict_additive Z O' φ₀
    ((RingedSpaceModuleAdjunction.homSheaf (coeffHom Z O' φ₀) ⋙
        coeffRestrict Z O' φ₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ≅
      (coeffRestrictComplex Z O' φ₀).obj ((coeffCoextendComplex Z O' φ₀).obj I) :=
  letI := homSheaf_comp_coeffRestrict_additive Z O' φ₀
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (coeffRestrict Z O' φ₀).mapIso
      ((RingedSpaceModuleAdjunction.homSheafIsoSheafCoextendScalars (coeffHom Z O' φ₀)).app
        (I.X n)))
    (fun n m _ ↦ by
      change (coeffRestrict Z O' φ₀).map
          ((RingedSpaceModuleAdjunction.homSheafIsoSheafCoextendScalars
            (coeffHom Z O' φ₀)).hom.app (I.X n)) ≫
          (coeffRestrict Z O' φ₀).map ((coeffCoextend Z O' φ₀).map (I.d n m)) =
        (coeffRestrict Z O' φ₀).map
            ((RingedSpaceModuleAdjunction.homSheaf (coeffHom Z O' φ₀)).map (I.d n m)) ≫
          (coeffRestrict Z O' φ₀).map
            ((RingedSpaceModuleAdjunction.homSheafIsoSheafCoextendScalars
              (coeffHom Z O' φ₀)).hom.app (I.X m))
      rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality])

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

section Complex

/-- The direct image `f₊ 𝒪_Y` as a sheaf of commutative rings on `X`. -/
abbrev pushforwardCommRingSheaf : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj Y.sheaf

/-- Coextension of scalars to `f₊ 𝒪_Y` followed by restriction of scalars, taken termwise on a
complex `I` of `𝒪_X`-modules, is the internal Hom complex from `f₊ 𝒪_Y`, in degree zero, to `I`.
See also [Stacks, Tag 0996 (2)]. -/
def coeffCoextendRestrictComplexIso (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) :
    (RingedSite.coeffRestrictComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
        (pushforwardCommRingSheaf f) ⟨f.c⟩).obj
        ((RingedSite.coeffCoextendComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
          (pushforwardCommRingSheaf f) ⟨f.c⟩).obj I) ≅
      (RingedSite.sheafHomComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
        ((single _ (ComplexShape.up ℤ) 0).obj
          ((RingedSite.coeffRestrict (DCAG.SheafOfModules.ringedSite X.sheaf)
            (pushforwardCommRingSheaf f) ⟨f.c⟩).obj (SheafOfModules.unit _))) I).obj := by
  let L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (RingedSite.coeffSite (DCAG.SheafOfModules.ringedSite X.sheaf)
        (pushforwardCommRingSheaf f)).O)) ℤ :=
    (single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _)
  let C := (RingedSite.coeffCoextendComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
    (pushforwardCommRingSheaf f) ⟨f.c⟩).obj I
  let e₂ : C ≅ (RingedSite.sheafHomComplex (RingedSite.coeffSite
      (DCAG.SheafOfModules.ringedSite X.sheaf) (pushforwardCommRingSheaf f)) L C).obj :=
    ((NatIso.mapHomologicalComplex
        (DCAG.SheafOfModules.InternalHom.unitInternalHomNatIso (Opens.grothendieckTopology X)
          (pushforwardCommRingSheaf f))
        (ComplexShape.up ℤ)).app C).symm ≪≫
      (RingedSite.sheafHomComplexSingleSourceIso (RingedSite.coeffSite
          (DCAG.SheafOfModules.ringedSite X.sheaf) (pushforwardCommRingSheaf f))
        (SheafOfModules.unit _) C).symm
  let s : (single _ (ComplexShape.up ℤ) 0).obj
        ((RingedSite.coeffRestrict (DCAG.SheafOfModules.ringedSite X.sheaf)
          (pushforwardCommRingSheaf f) ⟨f.c⟩).obj (SheafOfModules.unit _)) ≅
      (RingedSite.coeffRestrictComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
        (pushforwardCommRingSheaf f) ⟨f.c⟩).obj L :=
    ((HomologicalComplex.singleMapHomologicalComplex (RingedSite.coeffRestrict
        (DCAG.SheafOfModules.ringedSite X.sheaf) (pushforwardCommRingSheaf f) ⟨f.c⟩)
      (ComplexShape.up ℤ) 0).app (SheafOfModules.unit _)).symm
  exact (RingedSite.coeffRestrictComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
      (pushforwardCommRingSheaf f) ⟨f.c⟩).mapIso e₂ ≪≫
    RingedSite.coextHomComplexIso (DCAG.SheafOfModules.ringedSite X.sheaf)
      (pushforwardCommRingSheaf f) ⟨f.c⟩ L I ≪≫
    ((RingedSite.sheafHomComplexBifunctor (DCAG.SheafOfModules.ringedSite X.sheaf)).mapIso
      s.op).app I

/-- **The complex `ℰom(f₊ 𝒪_Y, I)`, taken termwise, is the internal Hom complex from `f₊ 𝒪_Y`, in
degree zero, to `I`**, for a complex `I` of `𝒪_X`-modules. -/
def homSheafCompRestrictScalarsComplexIso
    (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) :
    letI := homSheaf_comp_restrictScalars_additive f
    ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
        SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I ≅
      (RingedSite.sheafHomComplex (DCAG.SheafOfModules.ringedSite X.sheaf)
        ((single _ (ComplexShape.up ℤ) 0).obj
          ((RingedSite.coeffRestrict (DCAG.SheafOfModules.ringedSite X.sheaf)
            (pushforwardCommRingSheaf f) ⟨f.c⟩).obj (SheafOfModules.unit _))) I).obj :=
  letI := homSheaf_comp_restrictScalars_additive f
  (RingedSite.homSheafCoeffComplexIso (DCAG.SheafOfModules.ringedSite X.sheaf)
      (pushforwardCommRingSheaf f) ⟨f.c⟩ I :) ≪≫ coeffCoextendRestrictComplexIso f I

/-- For a K-injective complex `I`, the object `R ℰom_{𝒪_X}(f₊ 𝒪_Y, I)` is represented by
`ℰom(f₊ 𝒪_Y, I)`, taken termwise. -/
def derivedInternalHomPushforwardObjIsoOfIsKInjective
    (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) (hI : I.IsKInjective) :
    letI := homSheaf_comp_restrictScalars_additive f
    (derivedInternalHomPushforward f).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
        SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) := by
  letI := homSheaf_comp_restrictScalars_additive f
  have h := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    ((RingedSpaceModuleAdjunction.homSheaf f.toRingCatSheafHom ⋙
          SheafOfModules.restrictScalars f.toRingCatSheafHom).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) (exists_isKInjective_quasiIso X)).2
    DerivedCategory.Qh (derivedInternalHomPushforward f) (derivedInternalHomPushforwardUnit f) I hI
  exact (derivedInternalHomPushforward f).mapIso
      ((DerivedCategory.quotientCompQhIso _).app I).symm ≪≫
    (asIso ((derivedInternalHomPushforwardUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
    (DerivedCategory.quotientCompQhIso _).app _

/-- **The isomorphism `R ℰom_{𝒪_X}(f₊ 𝒪_Y, K) ≅ R 𝓗om_{𝒪_X}(f₊ 𝒪_Y, K)`** of the right derived
functor of `ℰom(f₊ 𝒪_Y, -)` with the derived internal Hom of `D(𝒪_X)`. -/
def derivedInternalHomPushforwardObjIso (K : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) :
    (derivedInternalHomPushforward f).obj K ≅
      ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj
        (op ((DerivedCategory.singleFunctor _ 0).obj
          ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf))))).obj K := by
  let R := DCAG.Injectives.functorialKInjectiveResolution (SheafOfModules.{u} X.ringCatSheaf)
  let K₀ := DerivedCategory.Q.objPreimage K
  let I := R.functor.obj K₀
  haveI : I.IsKInjective := R.isKInjective K₀
  haveI : QuasiIso (R.inclusion.app K₀) := R.quasiIso K₀
  let e : DerivedCategory.Q.obj I ≅ K :=
    (asIso (DerivedCategory.Q.map (R.inclusion.app K₀))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso K
  let M := (RingedSite.coeffRestrict (DCAG.SheafOfModules.ringedSite X.sheaf)
    (pushforwardCommRingSheaf f) ⟨f.c⟩).obj (SheafOfModules.unit _)
  exact (derivedInternalHomPushforward f).mapIso e.symm ≪≫
    derivedInternalHomPushforwardObjIsoOfIsKInjective f I (R.isKInjective K₀) ≪≫
    DerivedCategory.Q.mapIso (homSheafCompRestrictScalarsComplexIso f I) ≪≫
    (@RingedSite.derivedSheafHomComparison (DCAG.SheafOfModules.ringedSite X.sheaf) _
      ((single _ (ComplexShape.up ℤ) 0).obj M) I (R.isKInjective K₀)).symm ≪≫
    ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).op).app (DerivedCategory.Q.obj I) ≪≫
    ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj _).mapIso e

end Complex

end AlgebraicGeometry
