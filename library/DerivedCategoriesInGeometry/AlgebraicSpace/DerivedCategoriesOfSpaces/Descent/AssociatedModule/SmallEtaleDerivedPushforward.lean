/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.SectionwiseHomology
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineAcyclic
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.EtaleCohomology.SmallEtaleEnoughAffineObjects
public import SchemeTheory.PropertiesOfSchemes.ExactOnAffineOpens
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# The derived direct image to the small Zariski site

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  The
derived direct image `Rε_* : D(S_étale, 𝒪) ⥤ D(𝒪_S)` is right adjoint to `ε^*`.  On a K-injective
complex with quasi-coherent cohomology sheaves, `ε_*` commutes with cohomology.

## Main definitions

* `AlgebraicGeometry.SmallEtale.derivedRestrictModule`: `Rε_*`
* `AlgebraicGeometry.SmallEtale.derivedAssociatedModuleAdjunction`: `ε^* ⊣ Rε_*`

## Main results

* `AlgebraicGeometry.SmallEtale.isIso_homologyComparison_restrictModuleOfSheaf`: `H^q(ε_* I)` is
  `ε_* H^q(I)`

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w₁ w₂ u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `ε^*` and `ε_*` on sheaves of modules -/

/-- The functor `ε^*` is additive. -/
instance additive_associatedModuleOfSheaf : (associatedModuleOfSheaf B S hS).Additive :=
  SheafOfModules.pullback_additive (structureMap B S hS)

/-- The functor `ε^*` is right exact. -/
instance preservesFiniteColimits_associatedModuleOfSheaf :
    PreservesFiniteColimits (associatedModuleOfSheaf B S hS) :=
  ⟨fun _ _ _ ↦ preservesColimitsOfShape_associatedModuleOfSheaf B S hS _⟩

/-- The functor `ε_*`, the restriction of modules on the small étale site of `S` to the small
Zariski site. -/
abbrev restrictModuleOfSheaf :
    SheafOfModules.{u} (structureSheaf B S hS) ⥤ SheafOfModules.{u} S.ringCatSheaf :=
  restrictModule B S hS

/-- The adjunction `ε^* ⊣ ε_*`. -/
def associatedModuleOfSheafAdjunction :
    associatedModuleOfSheaf B S hS ⊣ restrictModuleOfSheaf B S hS :=
  associatedModuleAdjunction B S hS

/-- `ε_*` is additive. -/
instance additive_restrictModuleOfSheaf : (restrictModuleOfSheaf B S hS).Additive :=
  (associatedModuleOfSheafAdjunction B S hS).right_adjoint_additive

/-- The functor `ε_*` is left exact. -/
instance preservesFiniteLimits_restrictModuleOfSheaf :
    PreservesFiniteLimits (restrictModuleOfSheaf B S hS) :=
  have := (associatedModuleOfSheafAdjunction B S hS).rightAdjoint_preservesLimits
  inferInstance

/-- Every complex of modules on the small étale site of `S` has a K-injective resolution. -/
theorem exists_quasiIso_isKInjective
    (K : CochainComplex (SheafOfModules.{u} (structureSheaf B S hS)) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules.{u} (structureSheaf B S hS)) ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f :=
  ⟨(DCAG.Injectives.kInjectiveResolutionFunctor _).obj K,
    (DCAG.Injectives.kInjectiveResolutionInclusion _).app K, inferInstance, inferInstance⟩

/-! ### `ε_*` on the cohomology of a K-injective complex -/

open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison in
/-- For a K-injective complex `I` of modules on the small étale site of `S` with quasi-coherent
cohomology sheaves, the comparison `H^q(ε_* I) ⟶ ε_* H^q(I)` is an isomorphism. -/
theorem isIso_homologyComparison_restrictModuleOfSheaf
    (I : CochainComplex (SheafOfModules.{u} (structureSheaf B S hS)) ℤ) (hI : I.IsKInjective)
    (hqc : ∀ m, (I.homology m).IsQuasicoherentOnSite) (q : ℤ) :
    IsIso (homologyComparison (restrictModuleOfSheaf B S hS) I q) := by
  obtain ⟨hex, hepi⟩ := Scheme.exact_and_epi_of_isAffineOpen.{u} (X := S)
    (cyclesHomologyShortComplex (restrictModuleOfSheaf B S hS) I q) (fun U hU ↦ by
      have hU' : AlgebraicGeometry.IsAffine
          ((toScheme B S hS).obj ((opensToSmallEtale B S hS).obj U)) := hU
      exact DCAG.Cohomology.HypercohomologyEdge.exact_and_epi_sections_of_acyclic_cover
        (structureSheaf B S hS) I hI
        (fun V ↦ AlgebraicGeometry.IsAffine ((toScheme B S hS).obj V))
        (hasEnoughObjects_isAffine B S hS)
        (fun V hV p hp m ↦ isZero_rightDerived_evaluation_of_isAffine B S hS _ (hqc m) V hV p hp)
        hU' q)
  exact isIso_homologyComparison_of_exact_of_epi _ I q hex hepi

/-! ### `Rε_*` -/

section Derived

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- The functor `ε_*` from the homotopy category to the derived category. -/
abbrev restrictModuleToDerived :
    HomotopyCategory (SheafOfModules.{u} (structureSheaf B S hS)) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} S.ringCatSheaf) :=
  (restrictModuleOfSheaf B S hS).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The functor `ε_*` has a pointwise right derived functor. -/
instance restrictModuleToDerived_hasPointwiseRightDerivedFunctor :
    (restrictModuleToDerived B S hS).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf B S hS))
        (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      _, _, 0, _, _, 0} (restrictModuleToDerived B S hS) (exists_quasiIso_isKInjective B S hS)).1

/-- The derived direct image `Rε_* : D(S_étale, 𝒪) ⥤ D(𝒪_S)`. -/
abbrev derivedRestrictModule :
    DerivedCategory (SheafOfModules.{u} (structureSheaf B S hS)) ⥤
      DerivedCategory (SheafOfModules.{u} S.ringCatSheaf) :=
  (restrictModuleToDerived B S hS).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf B S hS)) (ComplexShape.up ℤ))

/-- The comparison `ε_* K ⟶ Rε_* K`. -/
abbrev derivedRestrictModuleUnit :
    restrictModuleToDerived B S hS ⟶ DerivedCategory.Qh ⋙ derivedRestrictModule B S hS :=
  (restrictModuleToDerived B S hS).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheaf B S hS)) (ComplexShape.up ℤ))

/-- The comparison `ε_* I ⟶ Rε_* I` is an isomorphism for a K-injective complex `I`. -/
theorem isIso_derivedRestrictModuleUnit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (structureSheaf B S hS)) ℤ) (hI : I.IsKInjective) :
    IsIso ((derivedRestrictModuleUnit B S hS).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (restrictModuleToDerived B S hS) (exists_quasiIso_isKInjective B S hS)).2
    DerivedCategory.Qh (derivedRestrictModule B S hS) (derivedRestrictModuleUnit B S hS) I hI

/-- The adjunction `ε^* ⊣ Rε_*` between `D(𝒪_S)` and `D(S_étale, 𝒪)`. -/
def derivedAssociatedModuleAdjunction :
    (associatedModuleOfSheaf B S hS).mapDerivedCategory ⊣ derivedRestrictModule B S hS :=
  DCAG.DerivedFunctor.derivedAdjunction
    (associatedModuleOfSheafAdjunction B S hS) (derivedRestrictModule B S hS)
    (derivedRestrictModuleUnit B S hS) (exists_quasiIso_isKInjective B S hS)

end Derived

end AlgebraicGeometry.SmallEtale
