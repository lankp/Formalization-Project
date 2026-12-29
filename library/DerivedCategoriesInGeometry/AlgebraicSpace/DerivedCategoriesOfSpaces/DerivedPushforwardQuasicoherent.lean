/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.ResolutionPropertyDescentSituation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import Preliminaries.CohomologyOnSites.TorAmplitude.IntervalDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisPushforwardTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectImage
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact

/-!
# The derived direct image on complexes with quasi-coherent cohomology

Let `f : Y ⟶ W` be a morphism of quasi-compact and quasi-separated algebraic spaces over a scheme
`S`.  This file proves that the unbounded derived direct image `Rf_*` carries `D_QCoh(𝒪_Y)` into
`D_QCoh(𝒪_W)` and has finite cohomological dimension there: there is an integer `N` with
`Rf_*E` living in degrees `≤ c + N` whenever `E` lives in degrees `≤ c`.  These are parts (1)
and (2) of [Stacks, Tag 08FA] for such morphisms.

## Implementation notes

The source deduces the bound from the uniform vanishing of Stacks 073G and the spectral sequence
of Stacks 015J.  Neither is used here.  The induction runs over the *source*: for an affine étale
object of the source the composite to the affine target is an affine morphism, where the bound is
`N = 0`; and across an elementary distinguished square `(U ⊆ W, V ⟶ W)` the Mayer–Vietoris
triangle `E ⟶ Rj_{U,*}E|_U ⊕ Rj_{V,*}E|_V ⟶ Rj_{U ×_W V,*}E|_{U ×_W V}` pushed forward along
`W ⟶ Z` raises the bound by one.  The general target is reduced to an affine one by restricting
to a surjective affine étale chart: quasi-coherence and vanishing descend along it.

The derived categories are the standard models `HasDerivedCategory.standard`, in which the
Mayer–Vietoris triangle of Stacks 08GW and the base change of Stacks 08GE are stated.  The
statements quantify over every right derived functor of the direct image.

## References

* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.SheafOfModules.Tensor (ringSheaf)
open CategoryTheory.PushforwardMayerVietoris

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
    fun E h₀ h₁ h₃ h₄ => ?_⟩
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

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_derivedPushforwardQuasicoherent
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.Space

end
