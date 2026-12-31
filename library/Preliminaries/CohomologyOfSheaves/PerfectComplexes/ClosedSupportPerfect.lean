/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/ClosedSupportPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalCriterion
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace

/-!
# Restriction to an open subspace and direct image along an isomorphism

These are lemmas for [Stacks, Tag 08DP]: the derived direct image along an open immersion of a
perfect object with cohomology supported on a closed subset is perfect.

## Main definitions

* `DCAG.Cohomology.ClosedSupportPerfect.pullbackOpenRestrictionIso`: the pullback along the
  inclusion of an open subspace is the restriction.
* `DCAG.Cohomology.ClosedSupportPerfect.derivedRestrictionAlongOpen`: the restriction on derived
  categories.
* `DCAG.Cohomology.ClosedSupportPerfect.modulePushforwardEquivalenceOfIso`: an isomorphism of ringed
  spaces induces an equivalence of the categories of modules.
* `DCAG.Cohomology.ClosedSupportPerfect.derivedRestrictionComplexIso`: the restriction of the object
  that a complex represents is represented by the restriction of the complex.

## References

* [Stacks Project, Tag 08DP](https://stacks.math.columbia.edu/tag/08DP)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
* [Stacks Project, Tag 09U6](https://stacks.math.columbia.edu/tag/09U6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect
open CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open CategoryTheory.Pretriangulated ZeroObject ExtensionByZeroModules

namespace DCAG.Cohomology.ClosedSupportPerfect

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  StrictlyPerfect.structureSheafOfRings CategoryTheory.Functor.sheafPushforwardContinuous

/-- The pullback of modules along a morphism of ringed spaces is a left adjoint. -/
instance modulePullback_isLeftAdjoint {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePullback f).IsLeftAdjoint :=
  (modulePullbackPushforwardAdjunction f).isLeftAdjoint

/-! ### Restriction to an open subspace -/

/-- The pullback along the inclusion of an open subspace is the restriction: both are left adjoint
to the direct image. -/
noncomputable def pullbackOpenRestrictionIso (X : RingedSpace.{u, u}) (U : Opens X) :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅
      HigherDirectImage.moduleRestriction X U := by
  change modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ jStar U (structureSheafRing X)
  exact Adjunction.leftAdjointUniq
    (modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding))
    (jStarAdjunction U (structureSheafRing X))

/-- The pullback along the inclusion of an open subspace preserves finite colimits. -/
noncomputable instance pullbackOpen_preservesFiniteColimits (X : RingedSpace.{u, u})
    (U : Opens X) :
    PreservesFiniteColimits (modulePullback (X.ofRestrict U.isOpenEmbedding)) := by
  have : (HigherDirectImage.moduleRestriction X U).PreservesHomology :=
    HigherDirectImage.moduleRestriction_preservesHomology X U
  have : PreservesFiniteColimits (HigherDirectImage.moduleRestriction X U) :=
    (HigherDirectImage.moduleRestriction X U).preservesFiniteColimits_of_preservesHomology
  exact preservesFiniteColimits_of_natIso
    (F := HigherDirectImage.moduleRestriction X U)
    (G := modulePullback (X.ofRestrict U.isOpenEmbedding))
    (pullbackOpenRestrictionIso X U).symm

/-- The restriction to an open subspace on derived categories. It is reducible since it only
abbreviates `mapDerivedCategory`. -/
noncomputable abbrev derivedRestrictionAlongOpen (X : RingedSpace.{u, u}) (U : Opens X) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategory

/-- The unit that makes `derivedRestrictionAlongOpen` a right derived functor. It is reducible since
it only abbreviates `mapDerivedCategoryFactorsh`. -/
noncomputable abbrev derivedRestrictionAlongOpenUnit (X : RingedSpace.{u, u}) (U : Opens X) :
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedRestrictionAlongOpen X U :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactorsh.inv

/-- The functor `derivedRestrictionAlongOpen` is a right derived functor of the restriction. -/
instance derivedRestrictionAlongOpen_isRightDerived (X : RingedSpace.{u, u}) (U : Opens X) :
    (derivedRestrictionAlongOpen X U).IsRightDerivedFunctor
      (derivedRestrictionAlongOpenUnit X U)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactorsh

/-! ### The direct image along an isomorphism of ringed spaces -/

/-- An isomorphism of ringed spaces induces an equivalence of the categories of modules, given by
the direct images. -/
noncomputable def modulePushforwardEquivalenceOfIso {X Y : RingedSpace.{u, u}} (e : X ≅ Y) :
    SheafOfModules.{u} (structureSheafRing X) ≌ SheafOfModules.{u} (structureSheafRing Y) :=
  CategoryTheory.Equivalence.mk (modulePushforward e.hom) (modulePushforward e.inv)
    (modulePushforwardComp e.hom e.inv ≪≫
        eqToIso (congrArg modulePushforward e.hom_inv_id) ≪≫
        modulePushforwardId X).symm
    (modulePushforwardComp e.inv e.hom ≪≫
      eqToIso (congrArg modulePushforward e.inv_hom_id) ≪≫
      modulePushforwardId Y)

/-- The direct image of modules along an isomorphism of ringed spaces is an equivalence. -/
noncomputable instance modulePushforwardIso_isEquivalence {X Y : RingedSpace.{u, u}}
    (e : X ≅ Y) : (modulePushforward e.hom).IsEquivalence :=
  (modulePushforwardEquivalenceOfIso e).isEquivalence_functor

/-- The direct image of modules along an isomorphism of ringed spaces preserves finite limits. -/
noncomputable instance modulePushforwardIso_preservesFiniteLimits {X Y : RingedSpace.{u, u}}
    (e : X ≅ Y) : PreservesFiniteLimits (modulePushforward e.hom) :=
  inferInstance

/-- The direct image of modules along an isomorphism of ringed spaces preserves finite colimits. -/
noncomputable instance modulePushforwardIso_preservesFiniteColimits {X Y : RingedSpace.{u, u}}
    (e : X ≅ Y) : PreservesFiniteColimits (modulePushforward e.hom) := by
  have : PreservesColimitsOfSize.{u, u} (modulePushforward e.hom) :=
    (modulePushforward e.hom).asEquivalence.toAdjunction.leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-! ### The restriction of complexes -/

/-- The functors `RingedSpace.restrictModules` and `moduleRestriction` are the same. -/
theorem restrictModules_eq_moduleRestriction (X : RingedSpace.{u, u}) (U : Opens X) :
    RingedSpace.restrictModules X U = HigherDirectImage.moduleRestriction X U := rfl

/-- The functor `RingedSpace.restrictModules` for the structure sheaf in the form
`structureSheafRing`, which
agrees with `StrictlyPerfect.structureSheafOfRings` only by unfolding. -/
noncomputable def restrictModulesRing (X : RingedSpace.{u, u}) (U : Opens X) :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding)) :=
  RingedSpace.restrictModules X U

/-- The restriction to an open subspace preserves zero morphisms. -/
noncomputable instance restrictModulesRing_preservesZeroMorphisms (X : RingedSpace.{u, u})
    (U : Opens X) : (restrictModulesRing X U).PreservesZeroMorphisms :=
  inferInstanceAs (Functor.PreservesZeroMorphisms (RingedSpace.restrictModules X U))

/-- The pullback along the inclusion of an open subspace is `restrictModulesRing`. -/
noncomputable def pullbackOpenRestrictModulesIso (X : RingedSpace.{u, u}) (U : Opens X) :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ restrictModulesRing X U :=
  pullbackOpenRestrictionIso X U ≪≫ eqToIso (restrictModules_eq_moduleRestriction X U).symm

/-- The restriction of the object that a complex represents is represented by the restriction of the
complex. -/
noncomputable def derivedRestrictionComplexIso (X : RingedSpace.{u, u}) (U : Opens X)
    (F : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    (derivedRestrictionAlongOpen X U).obj
        ((DerivedCategory.Q (C := SheafOfModules.{u} (structureSheafRing X))).obj F) ≅
      (DerivedCategory.Q (C := SheafOfModules.{u}
        (structureSheafRing (X.restrict U.isOpenEmbedding)))).obj
        (RingedSpace.restrictComplex F U) :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactors.app F ≪≫
    DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
      (pullbackOpenRestrictModulesIso X U) (ComplexShape.up ℤ)).app F)

/-! ### Extension by zero -/

variable {Y : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

/-- Extension by zero preserves finite colimits. -/
noncomputable instance jShriek_preservesFiniteColimits (V : Opens Y) :
    PreservesFiniteColimits (jShriek V O) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end DCAG.Cohomology.ClosedSupportPerfect

end
