/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/ClosedSupportPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SheafLevel
public import Preliminaries.CohomologyOfSheaves.BoundedApproximation
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalCriterion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Preliminaries.SheavesOnSpaces.Stalk.Restrict
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Preliminaries.Tags.StacksAttribute

/-!
# Perfectness of a derived direct image with closed support

Let `X` be a ringed space, `U ⊆ X` an open subspace and `j : U ⟶ X` the inclusion. If an object
`E` of the derived category of `𝒪_U`-modules is perfect and all of its cohomology sheaves are
supported on a subset of `U` whose image in `X` is closed, then `Rj_* E` is a perfect object of
the derived category of `𝒪_X`-modules. This is Stacks 08DP.

## Implementation notes

The local criterion for perfectness (Stacks 08CN) reduces the statement to exhibiting, on an
open covering of `X`, strictly perfect models for the restrictions of a complex representing
`Rj_* E`. The covering used has two kinds of member:

* the images in `X` of the members of a covering of `U` on which `E` has strictly perfect
  models. On such an image the model is transported from `U` by the base-change isomorphism of
  Stacks 08FE for the Cartesian square relating the two restrictions, together with Stacks 09U6
  for the pullback of a strictly perfect complex along the isomorphism of ringed spaces
  identifying a nested open with its image.
* the complement of the closed support, on which the zero complex is a model: this is where
  Stacks 08DF enters, identifying `Rj_* E` with the extension by zero of `E` and hence making
  its cohomology supported on the closed set, so that its restriction to the complement
  vanishes.

Three spellings of the structure sheaf of rings of a ringed space meet in this file:
`structureSheafRing X` (used by the pushforward and pullback functors, and so by Stacks 08FE),
`StrictlyPerfect.structureSheafOfRings X` (used by `StrictlyPerfect.OXMod` and so by Stacks 08CM,
08CN and the strictly perfect vocabulary), and
`ExtensionByZeroModules.resRing U (structureSheafRing X)` for the restriction to an open subspace
(used by Stacks 08DF). All three unfold to `(sheafCompose _ (forget₂ CommRingCat RingCat)).obj _`,
and the first two are verbatim copies of each other; but both are semireducible definitions, so a
goal mixing two of them is not type-correct at `implicit` transparency and neither a rewrite motive
nor instance search bridges them. Instead of relaxing the transparency globally, the first two are
made reducible at `implicit` transparency by `attribute [local implicit_reducible]`, and the third
-- which also involves Mathlib's semireducible `sheafCompose` and so cannot be reached that way --
is handled by taking the one hypothesis whose statement mentions both spellings,
`Functor.IsRightDerivedFunctor`, as an explicit argument of
`isIso_extensionByZeroToDerivedPushforward_app_of_supported'`, so that the identification is
discharged once by an application's own defeq check.

The lemmas of the section "Supports and vanishing in the derived category" are `private` helpers
of Stacks 08DF in
`library/Preliminaries/CohomologyOfSheaves/SupportedComplexes/PushforwardAndRestriction.lean`; they
are restated here because they are not exported, and making them public would let that section be
deleted.  `structureSheafHom_id` is the identity counterpart of
`RingedSpaceModuleAdjunction.structureSheafHom_comp`, which that file does not record.

## References

* [Stacks Project, Tag 08DP](https://stacks.math.columbia.edu/tag/08DP)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF), extension by zero and
  derived pushforward agree on objects with closed support.
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE), derived pushforward and
  restriction to an open.
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN), the local criterion for
  perfectness.
* [Stacks Project, Tag 09U6](https://stacks.math.columbia.edu/tag/09U6), pullback of a strictly
  perfect complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect
open CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open CategoryTheory.Pretriangulated ZeroObject ExtensionByZeroModules
open DCAG.Cohomology.SupportedComplexes (exactFunctorHomologyIso exactFunctorDerivedHomologyIso)

/- The `open` is restricted to names rather than wholesale: `PushforwardRestriction` also declares
a `CohomologySupportedOn` of its own, and an unrestricted `open` would shadow the `08DA`-tagged
`AlgebraicGeometry.CohomologySupportedOn` this file means by the name. -/
open DCAG.Cohomology.PushforwardRestriction (isZero_derived_of_homology_isZero isZero_sheafOfModules_of_stalk_isZero isZero_jStar_obj_of_stalk_isZero cohomologySupportedOn_of_iso isZero_derived_restrict_compl_of_supported)

namespace DCAG.Cohomology.ClosedSupportPerfect

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  StrictlyPerfect.structureSheafOfRings CategoryTheory.Functor.sheafPushforwardContinuous

/-! ### Pullback of strictly perfect complexes

Tag 09U6 is carried by `DCAG.StrictlyPerfect.Pullback.isStrictlyPerfect_modulePullback`
(in `Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces`),
at `RingedSpace.{u, u}` over the same vocabulary. The statement is proved again here, on the
finite-free comparison `RingedSpace.finiteFreeIsoFree` of this development, and is left
untagged. -/

/-- Pullback of sheaves of modules along a morphism of ringed spaces is a left adjoint. -/
instance modulePullback_isLeftAdjoint {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePullback f).IsLeftAdjoint :=
  (modulePullbackPushforwardAdjunction f).isLeftAdjoint

/-! ### Restriction along an open immersion as a pullback

`RingedSpaceModuleAdjunction.modulePullback` along `X.ofRestrict` and
`DCAG.Cohomology.HigherDirectImage.moduleRestriction` are both left adjoint to pushforward
along the open immersion, so they agree. This is what makes the exactness of restriction
available for the pullback functor, and hence makes the pullback functor an exact right derived
functor of itself. -/

/-- Pullback along the inclusion of an open subspace is ordinary restriction: both are left
adjoint to the pushforward. -/
noncomputable def pullbackOpenRestrictionIso (X : RingedSpace.{u, u}) (U : Opens X) :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅
      HigherDirectImage.moduleRestriction X U := by
  change modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ jStar U (structureSheafRing X)
  exact Adjunction.leftAdjointUniq
    (modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding))
    (jStarAdjunction U (structureSheafRing X))

/-- Pullback along an open immersion preserves finite colimits, because restriction does. -/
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

/-- The derived functor of restriction along an open immersion: restriction is exact, so it is
its own right derived functor. -/
noncomputable abbrev derivedRestrictionAlongOpen (X : RingedSpace.{u, u}) (U : Opens X) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategory

/-- The canonical unit exhibiting `derivedRestrictionAlongOpen` as a right derived functor. -/
noncomputable abbrev derivedRestrictionAlongOpenUnit (X : RingedSpace.{u, u}) (U : Opens X) :
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedRestrictionAlongOpen X U :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactorsh.inv

/-- `derivedRestrictionAlongOpen X U`, with unit `derivedRestrictionAlongOpenUnit X U`, is a right
derived functor of restriction to `U` with respect to quasi-isomorphisms. -/
instance derivedRestrictionAlongOpen_isRightDerived (X : RingedSpace.{u, u}) (U : Opens X) :
    (derivedRestrictionAlongOpen X U).IsRightDerivedFunctor
      (derivedRestrictionAlongOpenUnit X U)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactorsh

/-! ### Pushforward along an isomorphism of ringed spaces -/

/-- An isomorphism of ringed spaces induces an equivalence of the categories of modules, with
the two pushforwards as the two functors. -/
noncomputable def modulePushforwardEquivalenceOfIso {X Y : RingedSpace.{u, u}} (e : X ≅ Y) :
    SheafOfModules.{u} (structureSheafRing X) ≌ SheafOfModules.{u} (structureSheafRing Y) :=
  CategoryTheory.Equivalence.mk (modulePushforward e.hom) (modulePushforward e.inv)
    (modulePushforwardComp e.hom e.inv ≪≫
        eqToIso (congrArg modulePushforward e.hom_inv_id) ≪≫
        modulePushforwardId X).symm
    (modulePushforwardComp e.inv e.hom ≪≫
      eqToIso (congrArg modulePushforward e.inv_hom_id) ≪≫
      modulePushforwardId Y)

/-- Pushforward of modules along an isomorphism of ringed spaces is an equivalence. -/
noncomputable instance modulePushforwardIso_isEquivalence {X Y : RingedSpace.{u, u}}
    (e : X ≅ Y) : (modulePushforward e.hom).IsEquivalence :=
  (modulePushforwardEquivalenceOfIso e).isEquivalence_functor

/-- Pushforward of modules along an isomorphism of ringed spaces preserves finite limits. -/
noncomputable instance modulePushforwardIso_preservesFiniteLimits {X Y : RingedSpace.{u, u}}
    (e : X ≅ Y) : PreservesFiniteLimits (modulePushforward e.hom) :=
  inferInstance

/-- Pushforward of modules along an isomorphism of ringed spaces preserves finite colimits. -/
noncomputable instance modulePushforwardIso_preservesFiniteColimits {X Y : RingedSpace.{u, u}}
    (e : X ≅ Y) : PreservesFiniteColimits (modulePushforward e.hom) := by
  have : PreservesColimitsOfSize.{u, u} (modulePushforward e.hom) :=
    (modulePushforward e.hom).asEquivalence.toAdjunction.leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-! ### Comparing the derived functors on complexes -/

/-- The two spellings of restriction to an open subspace agree: the pseudo-coherence
development's `restrictModules` and the higher-direct-image development's
`moduleRestriction` are the same pushforward. -/
theorem restrictModules_eq_moduleRestriction (X : RingedSpace.{u, u}) (U : Opens X) :
    RingedSpace.restrictModules X U = HigherDirectImage.moduleRestriction X U := rfl

/-- Restriction of `𝒪_X`-modules to an open subspace, named at the `structureSheafRing` spelling
of the structure sheaf that this file uses throughout.

This is `AlgebraicGeometry.RingedSpace.restrictModules` and nothing else -- the body is that
functor -- but its *declared type* names the structure sheaf as `structureSheafRing` rather than
as `StrictlyPerfect.structureSheafOfRings`, and that is what makes it usable here. The two names
are one definition, identified for this file by the `implicit_reducible` attribute above; but
that attribute reaches `default`/`implicit` transparency, whereas typeclass resolution runs at
`instances` transparency, which it does not reach. So an instance proved for a functor whose
type is spelled with `structureSheafOfRings` is invisible to a goal spelled with
`structureSheafRing`, even though the two goals are the same goal. Giving the functor its own
name here gives it its own discrimination-tree key and its own instance at this file's spelling,
which is what lets `NatIso.mapHomologicalComplex` below find both of the instances it needs at
once. -/
noncomputable def restrictModulesRing (X : RingedSpace.{u, u}) (U : Opens X) :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding)) :=
  RingedSpace.restrictModules X U

/-- Restriction to an open subspace does not change the sections of a morphism, so it preserves
zero morphisms. This is `RingedSpace.restrictModules_preservesZeroMorphisms` restated at this
file's spelling of the structure sheaf. -/
noncomputable instance restrictModulesRing_preservesZeroMorphisms (X : RingedSpace.{u, u})
    (U : Opens X) : (restrictModulesRing X U).PreservesZeroMorphisms :=
  inferInstanceAs (Functor.PreservesZeroMorphisms (RingedSpace.restrictModules X U))

/-- Pullback along the inclusion of an open subspace is the restriction functor of the
pseudo-coherence development. -/
noncomputable def pullbackOpenRestrictModulesIso (X : RingedSpace.{u, u}) (U : Opens X) :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ restrictModulesRing X U :=
  pullbackOpenRestrictionIso X U ≪≫ eqToIso (restrictModules_eq_moduleRestriction X U).symm

/-- The derived restriction of the class of a complex is the class of the restricted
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

/-! ### Supports and vanishing in the derived category

The vanishing and support lemmas are hosted in
`library/Preliminaries/CohomologyOfSheaves/SupportedComplexes/PushforwardAndRestriction.lean` and
the comparison of an exact functor with homology in
`StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPushforward.lean`; this
module imports both and takes the names from them by the `open`s above. What remains here is the
exactness of restriction and extension by zero, and the form of Stacks 08DF part (2) that takes
the right-derived-functor datum explicitly. -/

variable {Y : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

-- Exactness of `j^*` was reproved here. It is now an unconditional global instance pair,
-- `ExtensionByZeroModules.jStar_preservesFiniteLimits` and `jStar_preservesFiniteColimits`,
-- so the local copies are gone and synthesis finds those.

/-- Extension by zero preserves finite colimits: it is a left adjoint. -/
noncomputable instance jShriek_preservesFiniteColimits (V : Opens Y) :
    PreservesFiniteColimits (jShriek V O) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-! ### Stacks 08DP -/

/-- Pushforward along the inclusion of an open subspace of a ringed space is additive.

This is `modulePushforward_additive`, reached across the identification of
`ExtensionByZeroModules.jPush` with `modulePushforward` along the open inclusion. That
identification is the `resRing`/`structureSheafRing` one again, so the `change` below is a defeq
check of two whole sheaves of rings; as an instance here it is checked once, rather than inside
each proof that needs the additivity. -/
private instance jPush_additive_of_ringedSpace (X : RingedSpace.{u, u}) (U : Opens X) :
    (jPush U (structureSheafRing X)).Additive := by
  change (modulePushforward (X.ofRestrict U.isOpenEmbedding)).Additive
  exact modulePushforward_additive (X.ofRestrict U.isOpenEmbedding)

end DCAG.Cohomology.ClosedSupportPerfect

end
