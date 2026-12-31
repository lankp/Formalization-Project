/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedAffinePushforwardPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentDerivedPushforwardAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.PerfectMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePerfectSections
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.ChartRestrictScalars
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffineAssociatedTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareStep
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSituation

/-!
# The derived direct image of a perfect complex along a morphism of affine schemes

Let `g : U' ⟶ U` be a morphism of affine schemes with rings `R ⟶ R'`, read as a morphism of
algebraic spaces, and `F` a perfect complex on `U'`. Then `RΓ(U, Rg_* F)` is a bounded complex of
finite projective `R'`-modules, read over `R`. If `g` is perfect, then it has finite Tor dimension
over `R`.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardCompRepresentedAffineSectionsIso`: the sections of `g_*
  F` over `U` are those of `F` over `U'`.
* `AlgebraicGeometry.Space.representedAffineAssociatedModulePushforwardIso`: the direct image of the
  quasi-coherent module of `M` is that of `M` read over `R`.

## Main results

* `AlgebraicGeometry.Space.nonempty_rightDerived_obj_iso_of_rightAcyclic`: a complex of acyclic
  modules computes the derived direct image.
* `exists_iso_representedAffineDerivedSections_derivedPushforward`: the complex of finite projective
  modules.
* `exists_hasTorAmplitudeCanonical_representedAffineDerivedSections_derivedPushforward`: the bound
  on the Tor dimension.

## References

* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 066K](https://stacks.math.columbia.edu/tag/066K)
* [Stacks Project, Tag 06BZ](https://stacks.math.columbia.edu/tag/06BZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of modules along a morphism of algebraic spaces is additive. -/
local instance additive_modulePushforward' {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (modulePushforward B S hS f).Additive :=
  modulePushforward_additive B S hS f

section RightDerived

variable {W Y : AlgebraicSpaces B S hS} (g : W ⟶ Y)
  (RF : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
  (α : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))]

include α in
/-- Let `K` be a complex of modules in degrees `≥ n` whose terms are acyclic for the direct image
`g_*`. Then `Rg_* K` is isomorphic to `g_* K`. -/
theorem nonempty_rightDerived_obj_iso_of_rightAcyclic
    (K : CochainComplex (Modules.{u, u} B S hS W.1 W.2) ℤ) (n : ℤ) [K.IsStrictlyGE n]
    (hK : ∀ i, (modulePushforward B S hS g).rightAcyclic (K.X i)) :
    Nonempty (RF.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((modulePushforward B S hS g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) := by
  obtain ⟨L, i, hi, hL, hLn⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
  obtain ⟨e⟩ := nonempty_rightDerived_obj_iso_of_isKInjective B S hS g RF α L
    (CochainComplex.isKInjective_of_injective L n)
  have hq : QuasiIso (((modulePushforward B S hS g).mapHomologicalComplex
      (ComplexShape.up ℤ)).map i) :=
    Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic (modulePushforward B S hS g) i
      ⟨n, inferInstance⟩ ⟨n, hLn⟩ hK
      (fun j => Functor.rightAcyclic_of_injective (modulePushforward B S hS g) (L.X j))
  exact ⟨RF.mapIso (asIso (DerivedCategory.Q.map i)) ≪≫ e ≪≫
    (asIso (DerivedCategory.Q.map (((modulePushforward B S hS g).mapHomologicalComplex
      (ComplexShape.up ℤ)).map i))).symm⟩

end RightDerived

section Affine

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- The ring map from the functions on `U` to those on `U'` of a morphism `U' ⟶ U`. -/
abbrev representedAffineRingHom :
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) →+* Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) :=
  (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map g)).hom

/-- Let `g : U' ⟶ U` be a morphism of affine schemes. The sections of `g_* F` over `U` are those of
`F` over `U'`, read over the functions on `U`. -/
def modulePushforwardCompRepresentedAffineSectionsIso :
    modulePushforward B S hS (representedSpaceMap B S hS g) ⋙ representedAffineSections B S hS U ≅
      representedAffineSections B S hS U' ⋙
        ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS g) :=
  conjugateIsoEquiv
    ((representedAffineAssociatedAdjunction B S hS U).comp
      (modulePullbackAdjunction B S hS (representedSpaceMap B S hS g)))
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (representedAffineRingHom B S hS g)).comp
      (representedAffineAssociatedAdjunction B S hS U'))
    (representedAffineAssociatedModulePullbackIso B S hS g).symm

/-- A quasi-coherent module on an affine scheme is the module associated with its sections. -/
theorem isIso_representedAffineAssociatedAdjunction_counit_app
    (N : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) :
    IsIso ((representedAffineAssociatedAdjunction B S hS U).counit.app N) :=
  isIso_representedAffineAssociatedAdjunction_counit_app_tensor B S hS U N hN

/-- Let `g : U' ⟶ U` be a morphism of affine schemes. The direct image of the module associated with
`M` is the module associated with `M`, read over the functions on `U`. -/
def representedAffineAssociatedModulePushforwardIso :
    representedAffineAssociated B S hS U' ⋙
        modulePushforward B S hS (representedSpaceMap B S hS g) ≅
      ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS g) ⋙
        representedAffineAssociated B S hS U :=
  have : _root_.AlgebraicGeometry.IsAffineHom (_root_.AlgebraicGeometry.SmallEtale.schemeHom
      (associatedBigEtaleSite B) g.left) := by
    rw [schemeHom_associatedBigEtaleSite]
    exact @AlgebraicGeometry.isAffineHom_of_isAffine _ _ _
      ‹IsAffine ((BigFppfOver.toScheme B S hS).obj U')›
      ‹IsAffine ((BigFppfOver.toScheme B S hS).obj U)›
  have hc' := fun M => isIso_representedAffineAssociatedAdjunction_counit_app B S hS
    ((modulePushforward B S hS (representedSpaceMap B S hS g)).obj
      ((representedAffineAssociated B S hS U').obj M))
    (isQuasicoherentOnSite_modulePushforward_representedSpaceMap B S hS g _
      (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U' M))
  have hc : IsIso (Functor.whiskerLeft (representedAffineAssociated B S hS U' ⋙
      modulePushforward B S hS (representedSpaceMap B S hS g))
        (representedAffineAssociatedAdjunction B S hS U).counit) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hc'
  (Functor.rightUnitor _).symm ≪≫
    (asIso (Functor.whiskerLeft (representedAffineAssociated B S hS U' ⋙
      modulePushforward B S hS (representedSpaceMap B S hS g))
        (representedAffineAssociatedAdjunction B S hS U).counit)).symm ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (representedAffineAssociated B S hS U')
      (Functor.isoWhiskerRight (modulePushforwardCompRepresentedAffineSectionsIso B S hS g)
        (representedAffineAssociated B S hS U)) ≪≫
    Functor.isoWhiskerRight
      ((asIso (representedAffineAssociatedAdjunction B S hS U').unit).symm)
      (ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS g) ⋙
        representedAffineAssociated B S hS U)

end Affine

section Base

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- Let `P` be a bounded below complex of modules over the ring of `U'`, and `P^~` the complex of
quasi-coherent modules on `U'`. For every right derived functor along `U' ⟶ U`, the derived direct
image of `P^~` is `(P|_R)^~`, for the ring `R` of `U`. -/
private theorem nonempty_iso_derivedPushforward_associated
    (P : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) ℤ) (a : ℤ)
    [P.IsStrictlyGE a] :
    letI := modulePushforward_additive B S hS (representedSpaceMap B S hS g)
    Nonempty ((DCAG.DerivedFunctor.totalRightDerived
        (modulePushforward B S hS (representedSpaceMap B S hS g))).obj (DerivedCategory.Q.obj
          (((representedAffineAssociated B S hS U').mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) ≅
      DerivedCategory.Q.obj (((representedAffineAssociated B S hS U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((ModuleCat.restrictScalars.{u, u, u}
          (representedAffineRingHom B S hS g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P))) := by
  let t := representedSpaceMap B S hS g
  let := modulePushforward_additive B S hS t
  let Φ' := representedAffineAssociated B S hS U'
  let Φ := representedAffineAssociated B S hS U
  let res := ModuleCat.restrictScalars.{u, u, u} (representedAffineRingHom B S hS g)
  let tp := modulePushforward B S hS t
  let C := (Φ'.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have : PreservesFiniteLimits tp :=
    have := (modulePullbackAdjunction B S hS t).rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} tp
  have hac (i : ℤ) : tp.rightAcyclic (C.X i) := by
    rw [rightAcyclic_iff_isZero_rightDerived]
    exact isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS t
      (isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS U' inferInstance)
        (isAffineSpace_yoneda B S hS U inferInstance))
      _ (isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U' (P.X i))
  have : CochainComplex.IsStrictlyGE C a :=
    DCAG.DerivedFunctor.isStrictlyGE_mapHomologicalComplex Φ' P a
  have := hasRightDerivedFunctor_modulePushforward B S hS t
  obtain ⟨e⟩ := nonempty_rightDerived_obj_iso_of_rightAcyclic B S hS t
    (DCAG.DerivedFunctor.totalRightDerived tp)
    ((DCAG.DerivedFunctor.homotopyMap tp).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) C a hac
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso
    (((Functor.mapHomologicalComplexCompIso (Iso.refl (Φ' ⋙ tp)) (ComplexShape.up ℤ)).app P).symm ≪≫
      (NatIso.mapHomologicalComplex (representedAffineAssociatedModulePushforwardIso B S hS g)
        (ComplexShape.up ℤ)).app P ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (res ⋙ Φ)) (ComplexShape.up ℤ)).app P)⟩

/-- Let `g : U' ⟶ U` be a morphism of affine schemes and `F` a perfect complex on `U'`. Then `RΓ(U,
Rg_* F)` is isomorphic to a bounded complex of finite projective modules over the functions on `U'`,
read over those on `U`. -/
theorem exists_iso_representedAffineDerivedSections_derivedPushforward
    (F : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')))
    (hF : (smallEtaleRingedSite B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')).IsPerfect F) :
    ∃ (P : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) ℤ)
      (a b : ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i, Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) (P.X i)) ∧
      (∀ i, Module.Projective Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) (P.X i)) ∧
      letI := modulePushforward_additive B S hS (representedSpaceMap B S hS g)
      Nonempty ((representedAffineDerivedSections B S hS U).obj
          ((DCAG.DerivedFunctor.totalRightDerived
            (modulePushforward B S hS (representedSpaceMap B S hS g))).obj F) ≅
        DerivedCategory.Q.obj (((ModuleCat.restrictScalars.{u, u, u}
          (representedAffineRingHom B S hS g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)) := by
  obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨eP⟩⟩ :=
    isPerfect_representedAffineDerivedSections_obj B S hS U' F hF
  refine ⟨P, a, b, ha, hb, hfin, hproj, ?_⟩
  let := modulePushforward_additive B S hS (representedSpaceMap B S hS g)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U' F
    (qcohDerived_of_isPerfect B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩ F hF)
  have := isIso_representedAffineDerivedAdjunction_unit B S hS U
  -- `F ≅ P^~`
  let e₁ := (asIso ((representedAffineDerivedAdjunction B S hS U').counit.app F)).symm ≪≫
    (representedAffineDerivedAssociated B S hS U').mapIso eP ≪≫
    (representedAffineAssociated B S hS U').mapDerivedCategoryFactors.app P
  obtain ⟨e₂⟩ := nonempty_iso_derivedPushforward_associated B S hS g P a
  exact ⟨(representedAffineDerivedSections B S hS U).mapIso
      ((DCAG.DerivedFunctor.totalRightDerived _).mapIso e₁ ≪≫ e₂ ≪≫
        ((representedAffineAssociated B S hS U).mapDerivedCategoryFactors.app _).symm) ≪≫
    (asIso ((representedAffineDerivedAdjunction B S hS U).unit.app _)).symm⟩

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] in
/-- A morphism of schemes that is perfect as a morphism of algebraic spaces is perfect. -/
theorem perfect_toScheme_map_of_isPerfect
    (hg : IsPerfect B S hS (representedSpaceMap B S hS g).hom) :
    _root_.AlgebraicGeometry.Perfect ((BigFppfOver.toScheme B S hS).map g) := by
  have : MorphismProperty.ContainsIdentities
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have := MorphismProperty.ContainsIdentities.inverseImage
    (P := (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}))
    (BigFppfOver.toScheme B S hS)
  have := MorphismProperty.RespectsIso.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)
  exact hg U' U (𝟙 _) (𝟙 _) g (MorphismProperty.presheaf_of_isIso _ _)
    (MorphismProperty.presheaf_of_isIso _ _)
    (by simp [schemeSpaceMap_hom])

/-- Let `g : U' ⟶ U` be a perfect morphism of affine schemes and `F` a perfect complex on `U'`. Then
`RΓ(U, Rg_* F)` has finite Tor dimension over the functions on `U`. -/
theorem exists_hasTorAmplitudeCanonical_representedAffineDerivedSections_derivedPushforward
    (hg : IsPerfect B S hS (representedSpaceMap B S hS g).hom)
    (F : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')))
    (hF : (smallEtaleRingedSite B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')).IsPerfect F) :
    letI := modulePushforward_additive B S hS (representedSpaceMap B S hS g)
    ∃ a b : ℤ, DCAG.TorAmplitude.HasTorAmplitudeCanonical
      Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((representedAffineDerivedSections B S hS U).obj
          ((DCAG.DerivedFunctor.totalRightDerived
            (modulePushforward B S hS (representedSpaceMap B S hS g))).obj F)) a b := by
  let := modulePushforward_additive B S hS (representedSpaceMap B S hS g)
  obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨e⟩⟩ :=
    exists_iso_representedAffineDerivedSections_derivedPushforward B S hS g F hF
  have hP : DCAG.TorAmplitude.HasTorAmplitudeCanonical
      Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) (DerivedCategory.Q.obj P) a b :=
    (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ _ a b).2
      ⟨P, fun i => inferInstance, ha, hb, ⟨Iso.refl _⟩⟩
  have := perfect_toScheme_map_of_isPerfect B S hS g hg
  let f := (BigFppfOver.toScheme B S hS).map g
  obtain ⟨c, d, hcd⟩ := hasFiniteTorDimensionCanonical_restrictScalars_appLE f ⊤
    (isAffineOpen_top _) ⊤ (isAffineOpen_top _) le_top P ⟨a, b, hP⟩
  have hφ : (f.appLE ⊤ ⊤ le_top).hom = representedAffineRingHom B S hS g :=
    congrArg CommRingCat.Hom.hom (DCAG.Descent.appLE_top_top f le_top)
  refine ⟨c, d, BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso ?_ c d hcd⟩
  refine ?_ ≪≫ e.symm
  change (ModuleCat.restrictScalars (f.appLE ⊤ ⊤ le_top).hom).mapDerivedCategory.obj
    (DerivedCategory.Q.obj P) ≅ _
  rw [hφ]
  exact (ModuleCat.restrictScalars
    (representedAffineRingHom B S hS g)).mapDerivedCategoryFactors.app P

end Base

end AlgebraicGeometry.Space

end
