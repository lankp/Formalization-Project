/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AffineEtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardOfComplex
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisPushforwardTag
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.ZeroLocality

/-!
# The derived direct image on complexes with quasi-coherent cohomology

Let `f : Y ⟶ W` be a morphism of quasi-compact and quasi-separated algebraic spaces over a scheme
`S`. The unbounded derived direct image `Rf_*` carries `D_QCoh(𝒪_Y)` into `D_QCoh(𝒪_W)` and has
finite cohomological dimension there: there is an integer `N` with `Rf_*E` living in degrees
`≤ c + N` whenever `E` lives in degrees `≤ c`. These are parts (1) and (2) of [Stacks, Tag 08FA] for
such morphisms.

## Implementation notes

The derived categories are the standard models `HasDerivedCategory.standard`, in which the
Mayer–Vietoris triangle of Stacks 08GW is stated. The statements quantify over every right derived
functor of the direct image.

## References

* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `D_QCoh(𝒪_X)` is a triangulated subcategory -/

/-- Quasi-coherence of modules on the small étale site of an algebraic space is a weak Serre
subcategory, in the five-term form of `WeakSerre.IsWeakSerre`. -/
theorem isWeakSerre_isQuasicoherentOnSite_of_isAlgebraicSpace
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    WeakSerre.IsWeakSerre (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O)) := by
  let := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS F hF
  refine ⟨inferInstance, (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).exists_prop_of_isWeakSerreClass,
    fun E h₀ h₁ h₃ h₄ ↦ ?_⟩
  exact ObjectProperty.prop_mid_of_exact₄ ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).prop_obj₂_of_exact)
    E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄

/-- `D_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`, at any model of the derived
category. -/
instance isTriangulated_derivedCategoryB_isQuasicoherentOnSite
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasDerivedCategory.{w} (Modules.{u, u} B S hS F hF)] :
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O))).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _
    (isWeakSerre_isQuasicoherentOnSite_of_isAlgebraicSpace B S hS F hF)

/-- `D_QCoh(𝒪_X)` is closed under isomorphisms in `D(𝒪_X)`, at any model of the derived
category. -/
instance isClosedUnderIsomorphisms_derivedCategoryB_isQuasicoherentOnSite
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasDerivedCategory.{w} (Modules.{u, u} B S hS F hF)] :
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (isWeakSerre_isQuasicoherentOnSite_of_isAlgebraicSpace B S hS F hF)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance] enoughInjectives_modules
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-! ### Arbitrary quasi-compact quasi-separated targets -/

end AlgebraicGeometry.Space

end
