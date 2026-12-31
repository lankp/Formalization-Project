/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseChange
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Čech complexes over an affine base

Let `X` be a scheme over `Spec A` with a family of affine opens that cover `X` and have affine
intersections, and `F` a quasi-coherent module.  The cohomology `Hᵐ(X, F)`, as a module over `A`, is
the cohomology of the alternating Čech complex.

## Main definitions

* `extendedAlternatingModuleComplex`: the alternating Čech complex in integral degrees, over the
  global functions.
* `baseAlternatingCechComplex`: the same complex over `A`.
* `homologyBaseAlternatingCechComplexIso`: the isomorphism of its cohomology with `Hᵐ(X, F)`.

## Main results

* `isStrictlyGE_baseAlternatingCechComplex`, `isStrictlyLE_baseAlternatingCechComplex`: the bounds
  for its degrees.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01FM, 07VK
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

universe u

namespace DCAG.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

/-- The restriction of scalars from the global functions to `A` is left exact. -/
local instance preservesFiniteLimits_baseRestriction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) :=
  inferInstance

/-- The restriction of scalars from the global functions to `A` is right exact. -/
local instance preservesFiniteColimits_baseRestriction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The restriction of scalars from the global functions to `A` commutes with homology. -/
local instance preservesHomology_baseRestriction {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) :
    (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).PreservesHomology :=
  inferInstance

section Bridge

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (F : X.Modules)

/-- The differentials of the alternating Čech complexes over the global functions and over `A`
agree. -/
theorem alternatingCechModuleComplex_restrictScalars_d (p : ℕ) :
    (((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (alternatingModuleComplex ⊤ U hU F)).d p (p + 1) =
      (DCAG.Cech.alternatingCechModuleComplex f U F).d p (p + 1) :=
  (congrArg (fun g ↦ (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).map g)
      (alternatingModuleComplex_d ⊤ U hU F p)).trans
    (DCAG.Cech.alternatingCechModuleComplex_d f U F p).symm

/-- The alternating Čech complex over the global functions is, over `A`, the one over `A`. -/
def alternatingCechModuleComplexIso :
    ((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (alternatingModuleComplex ⊤ U hU F) ≅
      DCAG.Cech.alternatingCechModuleComplex f U F :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro p q (rfl : p + 1 = q)
    rw [Iso.refl_hom, Iso.refl_hom, alternatingCechModuleComplex_restrictScalars_d f U hU F p]
    exact (Category.id_comp ((DCAG.Cech.alternatingCechModuleComplex f U F).d p (p + 1))).trans
      (Category.comp_id ((DCAG.Cech.alternatingCechModuleComplex f U F).d p (p + 1))).symm)

end Bridge

section DerivedIso

variable {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
  (F : X.Modules)

/-- The alternating Čech complex over the global functions, extended by zero to integral degrees. -/
def extendedAlternatingModuleComplex : CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} Γ(X, ⊤))).obj
    (alternatingModuleComplex ⊤ U hU F)

/-- The extended complex in degree `m ≥ 0`. -/
def extendedAlternatingModuleComplexXIso (m : ℕ) :
    (extendedAlternatingModuleComplex U hU F).X (m : ℤ) ≅
      alternatingCochainModuleObj ⊤ U hU F m :=
  (alternatingModuleComplex ⊤ U hU F).extendXIso ComplexShape.embeddingUpNat (i := m)
    (i' := (m : ℤ)) rfl

/-- The extended complex is zero in negative degrees. -/
theorem isZero_extendedAlternatingModuleComplex_X_of_neg (p : ℤ) (hp : p < 0) :
    IsZero ((extendedAlternatingModuleComplex U hU F).X p) :=
  (alternatingModuleComplex ⊤ U hU F).isZero_extend_X ComplexShape.embeddingUpNat p
    (fun m (hm : (m : ℤ) = p) ↦ by lia)

end DerivedIso

section OverBase

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (F : X.Modules)

/-- The alternating Čech complex over `A` in integral degrees. -/
def baseAlternatingCechComplex : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (extendedAlternatingModuleComplex U hU F)

/-- The alternating Čech complex over `A` in degree `m ≥ 0`. -/
def baseAlternatingCechComplexXIso (m : ℕ) :
    (baseAlternatingCechComplex f U hU F).X (m : ℤ) ≅
      (DCAG.Cech.alternatingCechModuleComplex f U F).X m :=
  (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapIso
    (extendedAlternatingModuleComplexXIso U hU F m)

/-- The alternating Čech complex over `A` is zero in negative degrees. -/
theorem isZero_baseAlternatingCechComplex_X_of_neg (p : ℤ) (hp : p < 0) :
    IsZero ((baseAlternatingCechComplex f U hU F).X p) :=
  (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).map_isZero
    (isZero_extendedAlternatingModuleComplex_X_of_neg U hU F p hp)

/-- The alternating Čech complex over `A` lies in degrees at least zero. -/
instance isStrictlyGE_baseAlternatingCechComplex :
    CochainComplex.IsStrictlyGE (baseAlternatingCechComplex f U hU F) 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).2 (isZero_baseAlternatingCechComplex_X_of_neg f U hU F)

/-- The alternating Čech complex over `A` is zero from the number of members of the cover on. -/
theorem isZero_baseAlternatingCechComplex_X_of_card_le [Fintype I] (p : ℤ)
    (hp : (Fintype.card I : ℤ) ≤ p) : IsZero ((baseAlternatingCechComplex f U hU F).X p) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ p)
  have : Subsingleton (DCAG.Cech.alternatingCechModuleObj f U F m) :=
    DCAG.Cech.subsingleton_alternatingSubmodule f U F (by exact_mod_cast hp)
  refine IsZero.of_iso ?_ (baseAlternatingCechComplexXIso f U hU F m)
  rw [DCAG.Cech.alternatingCechModuleComplex_X]
  exact ModuleCat.isZero_of_subsingleton _

/-- The alternating Čech complex over `A` lies in degrees at most the number of members of the
cover. -/
instance isStrictlyLE_baseAlternatingCechComplex [Fintype I] :
    CochainComplex.IsStrictlyLE (baseAlternatingCechComplex f U hU F)
      (Fintype.card I : ℤ) :=
  (CochainComplex.isStrictlyLE_iff _ _).2 fun p hp ↦
    isZero_baseAlternatingCechComplex_X_of_card_le f U hU F p hp.le

/-- The alternating Čech complex over `A` is the extension by zero of the one in natural degrees. -/
def baseAlternatingCechComplexIsoExtend :
    baseAlternatingCechComplex f U hU F ≅
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).obj
        (DCAG.Cech.alternatingCechModuleComplex f U F) :=
  (@DCAG.DerivedIndexing.mapExtendIso ℕ ℤ (ComplexShape.up ℕ) (ComplexShape.up ℤ)
      (ModuleCat.{u} Γ(X, ⊤)) (ModuleCat.{u} A) _ _ _ _ _ _
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) inferInstance
      ComplexShape.embeddingUpNat (alternatingModuleComplex ⊤ U hU F)).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapIso
      (alternatingCechModuleComplexIso f U hU F)

end OverBase

section Finiteness

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (F : X.Modules)

/-- The cohomology of the alternating Čech complex over `A` in degree `m` is `Hᵐ(X, F)`, if the
members of the cover and their intersections are affine. -/
def homologyBaseAlternatingCechComplexIso [LinearOrder I] [F.IsQuasicoherent]
    (haff : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U (s k))) (m : ℕ) :
    (baseAlternatingCechComplex f U hU F).homology (m : ℤ) ≅
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).obj
        ((((AlgebraicGeometry.moduleGlobalSections X)).rightDerived m).obj F) :=
  ShortComplex.mapHomologyIso ((extendedAlternatingModuleComplex U hU F).sc (m : ℤ))
      (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom) ≪≫
    (ModuleCat.restrictScalars.{u} (DCAG.Cech.globalRingHom f).hom).mapIso
      ((alternatingModuleComplex ⊤ U hU F).extendHomologyIso ComplexShape.embeddingUpNat
          (j := m) (j' := (m : ℤ)) rfl ≪≫
        alternatingCechHomologyModuleIso ⊤ U hU F m ≪≫
        (DCAG.Cohomology.CechIso.cechHomologyIsoRightDerived X ⊤ U hU haff F m).symm)

end Finiteness

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections
