/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/OpenImmersionRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.RestrictionAlongAnOpenImmersion
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOnSpaces.Functors.Module.EnoughInjectives
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# The derived pullback along an open immersion is restriction

Let `f : X ⟶ Y` be a morphism of ringed spaces with `f^*` exact. Then the derived pullback `Lf^*` is
the functor that `f^*` induces on derived categories. This applies to an open immersion, where `f^*`
is the restriction.

## Main definitions

* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackIsoMapDerivedCategory`: the isomorphism
  `Lf^* ≅ D(f^*)`.
* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionIso`: the case of an open
  immersion.
* `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso`: for the inclusion `j_U`
  of an open subspace, `Lj_U^*` is the derived restriction to `U`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.HigherDirectImage

namespace DCAG.Cohomology.DerivedOpenImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Exact pullback is its own left derived functor -/

/-- For a morphism `f` of ringed spaces with `f^*` exact, the isomorphism `Lf^* ≅ D(f^*)`. -/
def derivedPullbackIsoMapDerivedCategory {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)] :
    derivedPullback f ≅ (modulePullback f).mapDerivedCategory :=
  DCAG.Homology.leftDerivedIsoMapDerivedCategory (modulePullback f)
    (derivedPullback f) (derivedPullbackComparison f)

/-! ### Pullback along an open immersion -/

section OpenImmersion

variable {X Y : RingedSpace.{u, u}} (i : X ⟶ Y) [SheafedSpace.IsOpenImmersion i]

/-- The pullback along an open immersion of ringed spaces preserves homology. -/
instance modulePullbackOpenImmersion_preservesHomology :
    (modulePullback i).PreservesHomology :=
  DCAG.Cohomology.openImmersionModulePullback_preservesHomology i

/-- Pullback along an open immersion of ringed spaces is right exact. -/
instance modulePullbackOpenImmersion_preservesFiniteColimits :
    PreservesFiniteColimits (modulePullback i) :=
  (modulePullback i).preservesFiniteColimits_of_preservesHomology

/-- The derived pullback along an open immersion of ringed spaces is the functor induced by the
exact functor `i^*`. -/
def derivedPullbackOpenImmersionIso :
    derivedPullback i ≅ (modulePullback i).mapDerivedCategory :=
  derivedPullbackIsoMapDerivedCategory i

end OpenImmersion

/-! ### Restriction to an open subspace -/

section Open

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The pullback along the inclusion of an open subspace is the restriction of modules. -/
def modulePullbackJStarIso :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ jStar U (structureSheafRing X) :=
  (DCAG.Cohomology.RelativeMayerVietoris.modulePullbackOpenInclusionIso X U).symm

attribute [local instance] jStar_preservesFiniteLimits jStar_preservesFiniteColimits

/-- The derived pullback along the inclusion of an open subspace `U` is the functor induced by the
restriction of modules to `U`. -/
def derivedPullbackModuleRestrictionIso :
    derivedPullback (X.ofRestrict U.isOpenEmbedding) ≅
      (moduleRestriction X U).mapDerivedCategory := by
  have hadd : (moduleRestriction X U).Additive := inferInstance
  have hlim : PreservesFiniteLimits (moduleRestriction X U) := inferInstance
  have hcolim : PreservesFiniteColimits (moduleRestriction X U) := inferInstance
  exact @DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso _ _ _ _ _ _ _ _
    (modulePullback (X.ofRestrict U.isOpenEmbedding)) (moduleRestriction X U)
    inferInstance hadd hlim hcolim
    (derivedPullback (X.ofRestrict U.isOpenEmbedding))
    (derivedPullbackComparison (X.ofRestrict U.isOpenEmbedding)) inferInstance
    (DCAG.Cohomology.RelativeMayerVietoris.modulePullbackOpenInclusionIso X U).symm

/-- The derived pullback along the inclusion of an open subspace `U` is the functor induced by
`ExtensionByZeroModules.jStar`. -/
def derivedPullbackOpenRestrictionIso :
    (derivedPullback (X.ofRestrict U.isOpenEmbedding) :
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
        DerivedCategory (SheafOfModules.{u} (resRing U (structureSheafRing X)))) ≅
      (jStar U (structureSheafRing X)).mapDerivedCategory := by
  exact derivedPullbackModuleRestrictionIso X U

end Open

end DCAG.Cohomology.DerivedOpenImmersion

end

