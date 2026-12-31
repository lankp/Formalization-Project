/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiPullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Derived sections across `ε` on an affine representable algebraic space

Let `T` be an object of the big fppf site over `S` whose underlying scheme `X_0` is affine, and let
`ε : (X_étale, 𝒪_X) ⟶ (X_{0,Zar}, 𝒪_{X_0})` be the comparison morphism for the algebraic space
`X = yoneda.obj T`. For `F ∈ D_QCoh(𝒪_{X_0})` the derived sections of `Lε^* F` over `X` are the
derived sections of `F` over `X_0`:

`RΓ(X, Lε^* F) ≅ RΓ(X_0, F)`.

## Main results

* `Scheme.specSectionsIso`: sections through `X_0 ≅ Spec Γ(X_0, 𝒪)` are the sections over `X_0`.
* `Space.nonempty_representedAffineDerivedSections_representedZariskiDerivedPullback_iso`:
  **`RΓ(X, Lε^* F) ≅ RΓ(X_0, F)`** for `F ∈ D_QCoh(𝒪_{X_0})`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsAffine X]

/-- The isomorphism `X ≅ Spec Γ(X, 𝒪_X)` induces the identity on the scalars `Γ(X, 𝒪_X)` of global
sections. -/
theorem isoSpec_hom_appTop_ΓSpecIso_inv_smul (M : X.Modules) (r : Γ(X, ⊤))
    (x : Γ(M, ⊤)) : (X.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv r)) • x = r • x := by
  have h : X.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv r) = r := by
    change X.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv r) = r
    rw [Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  rw [h]

/-- The `Γ(X, 𝒪_X)`-module of global sections of the direct image of `M` along `X ≅ Spec Γ(X, 𝒪_X)`
is that of `M`. -/
def specSectionsIsoApp (M : X.Modules) :
    (Scheme.Modules.pushforward X.isoSpec.hom ⋙ moduleSpecΓFunctor (R := Γ(X, ⊤))).obj M ≅
      (DCAG.Cohomology.sectionsFunctor X ⊤).obj M :=
  (AddEquiv.toLinearEquiv
    (M := ↑((Scheme.Modules.pushforward X.isoSpec.hom ⋙ moduleSpecΓFunctor (R := Γ(X, ⊤))).obj M))
    (M₂ := ↑((DCAG.Cohomology.sectionsFunctor X ⊤).obj M))
    (by rfl) (fun r x ↦ isoSpec_hom_appTop_ΓSpecIso_inv_smul X M r x)).toModuleIso

/-- `AlgebraicGeometry.Space.specSectionsIsoApp`, naturally in `M`. -/
def specSectionsIso :
    Scheme.Modules.pushforward X.isoSpec.hom ⋙ moduleSpecΓFunctor (R := Γ(X, ⊤)) ≅
      DCAG.Cohomology.sectionsFunctor X ⊤ :=
  NatIso.ofComponents (specSectionsIsoApp X) fun _ ↦ rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The inverse of the equivalence of module categories of Stacks 04M0, in its reindexing form, is
the transport `AlgebraicGeometry.Space.representedModuleRestriction`. -/
def representedSmallEtaleModuleEquivalenceInverseAdjointIso :
    (representedSmallEtaleModuleEquivalence B S hS T).inverse ≅
      representedModuleRestriction B S hS T :=
  Adjunction.rightAdjointUniq (representedSmallEtaleModuleEquivalence B S hS T).toAdjunction
    ((representedModuleEquivalence.{u, u} B S hS T).toAdjunction.ofNatIsoLeft
      (representedModulePushforwardIsoSmallEtaleModuleEquivalenceFunctor B S hS T))

variable [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

/-- The sections over an affine represented algebraic space are the sections over its scheme of
`ε_*`. -/
def representedAffineSectionsIso :
    representedAffineSections B S hS T ≅
      representedZariskiModulePushforward B S hS T ⋙
        (Scheme.Modules.pushforward ((BigFppfOver.toScheme B S hS).obj T).isoSpec.hom ⋙
          moduleSpecΓFunctor (R := Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))) :=
  Functor.isoWhiskerRight (representedSmallEtaleModuleEquivalenceInverseAdjointIso T) _ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (representedZariskiModulePushforwardIso B S hS T).symm _

/-- The sections over an affine represented algebraic space are the sections over its scheme of
`ε_*`. -/
def representedAffineSectionsZariskiIso :
    representedAffineSections B S hS T ≅
      representedZariskiModulePushforward B S hS T ⋙
        DCAG.Cohomology.sectionsFunctor
          (representedScheme B S hS T) ⊤ :=
  representedAffineSectionsIso T ≪≫
    Functor.isoWhiskerLeft _
      (Scheme.specSectionsIso (representedScheme B S hS T))

/-- For a K-injective complex `I` of modules on an affine represented algebraic space,
`RΓ(X, I) ≅ RΓ(X_0, ε_* I)`. -/
theorem nonempty_representedAffineDerivedSections_iso_of_isKInjective
    (I : CochainComplex
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace T))) ℤ)
    [hI : I.IsKInjective] :
    Nonempty ((representedAffineDerivedSections B S hS T).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≅
      (derivedSectionsUnbounded (representedScheme B S hS T) ⊤).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          ((Functor.mapHomologicalComplex
            (representedZariskiModulePushforward B S hS T)
              (ComplexShape.up ℤ)).obj I)))) := by
  have hJ : CochainComplex.IsKInjective
      ((Functor.mapHomologicalComplex
        (representedZariskiModulePushforward B S hS T)
          (ComplexShape.up ℤ)).obj I) :=
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _
      (representedZariskiModuleAdjunction B S hS T) I
  have := isGrothendieckAbelian_modules B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)
  have h₁ := DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective
    ((representedAffineSections B S hS T).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh) DerivedCategory.Qh (representedAffineDerivedSections B S hS T)
    (Functor.totalRightDerivedUnit _ _ _) I hI
  have h₂ := DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective
    ((DCAG.Cohomology.sectionsFunctor
        (representedScheme B S hS T) ⊤).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh
    (derivedSectionsUnbounded (representedScheme B S hS T) ⊤)
    (derivedSectionsUnboundedUnit (representedScheme B S hS T) ⊤)
      _ hJ
  have := Functor.preservesZeroMorphisms_of_iso (representedAffineSectionsZariskiIso T)
  exact ⟨(@asIso _ _ _ _ _ h₁).symm ≪≫
    DerivedCategory.Qh.mapIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).mapIso
      ((NatIso.mapHomologicalComplex (representedAffineSectionsZariskiIso T)
        (ComplexShape.up ℤ)).app I ≪≫ Iso.refl _)) ≪≫
    @asIso _ _ _ _ _ h₂⟩

/-- For `F ∈ D_QCoh(𝒪_{X_0})` on an affine represented algebraic space,
`RΓ(X, Lε^* F) ≅ RΓ(X_0, F)`. -/
theorem nonempty_representedAffineDerivedSections_representedZariskiDerivedPullback_iso
    (F : DerivedCategory (representedScheme B S hS T).Modules)
    (hF : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj F).IsQuasicoherent) :
    Nonempty ((representedAffineDerivedSections B S hS T).obj
        ((representedZariskiDerivedPullback B S hS T).obj F) ≅
      (derivedSectionsUnbounded
        (representedScheme B S hS T) ⊤).obj F) := by
  obtain ⟨I, hI, ⟨eI⟩⟩ := DCAG.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace T)))
    DerivedCategory.Qh ((representedZariskiDerivedPullback B S hS T).obj F)
  have : I.IsKInjective := hI
  obtain ⟨e⟩ := nonempty_representedAffineDerivedSections_iso_of_isKInjective T I
  have h₁ := isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective B S hS T I hI
  have h₂ := isIso_representedZariskiDerivedAdjunction_unit_app B S hS T F hF
  exact ⟨(representedAffineDerivedSections B S hS T).mapIso eI.symm ≪≫ e ≪≫
    (derivedSectionsUnbounded (representedScheme B S hS T) ⊤).mapIso
      (@asIso _ _ _ _ _ h₁ ≪≫ (representedZariskiDerivedPushforward B S hS T).mapIso eI ≪≫
        (@asIso _ _ _ _ _ h₂).symm)⟩

end AlgebraicGeometry.Space
