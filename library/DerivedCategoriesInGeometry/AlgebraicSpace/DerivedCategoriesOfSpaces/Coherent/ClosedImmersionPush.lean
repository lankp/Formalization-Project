/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CountableCohomologyQcqsEtale
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FiniteModulePushforward

/-!
# The direct image of coherent modules along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces, with `X` locally Noetherian.  The direct
image is an exact and fully faithful functor $\operatorname{Coh}(Z) \to \operatorname{Coh}(X)$, and
$\mathbf{R}i_\ast$ is computed by it termwise.

## Main definitions

* `DCAG.AlgebraicSpace.pushIsoMapDerivedCategory`: for a morphism `f` with exact direct
  image, `Rf_*` is the functor induced by `f_*`.
* `DCAG.AlgebraicSpace.cohPush`: the direct image of coherent modules along a closed
  immersion.
* `DCAG.AlgebraicSpace.cohPushDerivedIso`: it induces `Ri_*`.
* `DCAG.AlgebraicSpace.cohPushCompIso`: it is compatible with composition.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04CJ.

## Tags

closed immersion, coherent module, direct image
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Z : AlgebraicSpaces B S hS}

/-- If the direct image `f_*` of modules is exact, then `Rf_*` is the functor which it induces on
the derived categories. -/
def pushIsoMapDerivedCategory (f : Z ⟶ X) [(modulePushforward B S hS f).Additive]
    [PreservesFiniteLimits (modulePushforward B S hS f)]
    [PreservesFiniteColimits (modulePushforward B S hS f)] :
    push f ≅ (modulePushforward B S hS f).mapDerivedCategory :=
  haveI := isGrothendieckAbelian_modules B S hS Z.1 Z.2
  smallEtaleDerivedModulePushforwardIso B S hS f ≪≫ totalRightDerivedIsoMapDerivedCategoryOfExact _

variable (hX : HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)
  (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)

/-- The direct image of coherent modules along a closed immersion into a locally Noetherian
algebraic space. -/
def cohPush : CoherentModules.{u, u} B S hS Z.1 Z.2 ⥤ CoherentModules.{u, u} B S hS X.1 X.2 :=
  (isCoherent.{u, u} B S hS X.1 X.2).lift
    ((isCoherent.{u, u} B S hS Z.1 Z.2).ι ⋙ modulePushforward B S hS i)
    fun G ↦ isCoherent_modulePushforward_of_isClosedImmersion B S hS hX i hi G.obj G.property

/-- The direct image of coherent modules is the direct image of modules. -/
def cohPushCompιIso : cohPush hX i hi ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι ≅
    (isCoherent.{u, u} B S hS Z.1 Z.2).ι ⋙ modulePushforward B S hS i :=
  Iso.refl _

instance additive_cohPush : (cohPush hX i hi).Additive :=
  have := modulePushforward_additive B S hS i
  have : (cohPush hX i hi ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι).Additive :=
    inferInstanceAs ((isCoherent.{u, u} B S hS Z.1 Z.2).ι ⋙ modulePushforward B S hS i).Additive
  Functor.additive_of_comp_faithful _ (isCoherent.{u, u} B S hS X.1 X.2).ι

instance full_cohPush : (cohPush hX i hi).Full :=
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  Functor.Full.of_comp_faithful_iso (cohPushCompιIso hX i hi)

instance faithful_cohPush : (cohPush hX i hi).Faithful :=
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  Functor.Faithful.of_comp_iso (cohPushCompιIso hX i hi)

instance preservesFiniteLimits_cohPush : PreservesFiniteLimits (cohPush hX i hi) :=
  have : PreservesFiniteLimits (cohPush hX i hi ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι) :=
    inferInstanceAs (PreservesFiniteLimits
      ((isCoherent.{u, u} B S hS Z.1 Z.2).ι ⋙ modulePushforward B S hS i))
  preservesFiniteLimits_of_reflects_of_preserves _ (isCoherent.{u, u} B S hS X.1 X.2).ι

instance preservesFiniteColimits_cohPush : PreservesFiniteColimits (cohPush hX i hi) :=
  have := preservesFiniteColimits_modulePushforward_of_isClosedImmersion B S hS i hi
  have : PreservesFiniteColimits (cohPush hX i hi ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι) :=
    inferInstanceAs (PreservesFiniteColimits
      ((isCoherent.{u, u} B S hS Z.1 Z.2).ι ⋙ modulePushforward B S hS i))
  preservesFiniteColimits_of_reflects_of_preserves _ (isCoherent.{u, u} B S hS X.1 X.2).ι

/-- The functor `D(Coh(Z)) ⥤ D(Coh(X))` induced by the direct image along a closed immersion
`i : Z ⟶ X` is compatible with `Ri_* : D(𝒪_Z) ⥤ D(𝒪_X)`. -/
def cohPushDerivedIso :
    (cohPush hX i hi).mapDerivedCategory ⋙ (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory ≅
      (isCoherent.{u, u} B S hS Z.1 Z.2).ι.mapDerivedCategory ⋙ push i :=
  haveI := preservesFiniteColimits_modulePushforward_of_isClosedImmersion B S hS i hi
  haveI := modulePushforward_additive B S hS i
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (cohPushCompιIso hX i hi) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.isoWhiskerLeft _ (pushIsoMapDerivedCategory i).symm

/-- The direct image of coherent modules along closed immersions `j : W ⟶ Z` and `i : Z ⟶ X` is the
direct image along their composite. -/
def cohPushCompIso {W : AlgebraicSpaces B S hS}
    (hZ : HasEtaleLocalProperty B S hS Z.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V)
    (j : W ⟶ Z) (hj : IsClosedImmersion B S hS j.hom) {k : W ⟶ X}
    (hk : IsClosedImmersion B S hS k.hom) (h : j ≫ i = k) :
    cohPush hZ j hj ⋙ cohPush hX i hi ≅ cohPush hX k hk :=
  let e : modulePushforward B S hS j ⋙ modulePushforward B S hS i ≅ modulePushforward B S hS k :=
    modulePushforwardCompIso B S hS j i ≪≫ eqToIso (by rw [h])
  Functor.fullyFaithfulCancelRight (isCoherent.{u, u} B S hS X.1 X.2).ι
    (Functor.isoWhiskerLeft (isCoherent.{u, u} B S hS W.1 W.2).ι e)

end DCAG.AlgebraicSpace
