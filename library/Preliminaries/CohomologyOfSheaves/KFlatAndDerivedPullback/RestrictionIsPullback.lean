/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/RestrictionIsPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Composition
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction to an open subspace is pullback along the open immersion

Let `(X, 𝒪_X)` be a ringed space and `U ⊆ X` open. Restriction of modules to `(U, 𝒪_X|_U)` is left
adjoint to pushforward along the open immersion `j_U`, and therefore isomorphic to pullback along
`j_U`. For a morphism of ringed spaces `f : X ⟶ Y` and `V ⊆ Y` open, the equality
`j_{f⁻¹(V)} ≫ f = f|_{f⁻¹(V)} ≫ j_V` gives that restriction commutes with pullback, for modules and
degreewise for complexes. The functors are not derived.

## Main definitions

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.siteRestrictionAdjunction`: restriction is
  left adjoint to pushforward along `j_U`.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.restrictModulesIsoPullback`: restriction is
  pullback along `j_U`.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.restrictModulesPullbackCompIso`,
  `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.restrictComplexPullbackIso`: restriction
  commutes with pullback, for modules and for complexes.

## Implementation notes

The ring sheaf of `X` is written `StrictlyPerfect.structureSheafOfRings X` for restriction and
`structureSheafRing X` for pullback. The two are equal by `rfl`, but instance search does not see
it, so that additivity of the composites is proved by naming the instances.

## References

* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.Cohomology.HigherDirectImage

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u

/-- Restriction to an open subspace is left adjoint to pushforward along the open immersion. -/
@[sga "4 IV 13.4" "special case", sga "4 Vbis 1.3.6" "special case"]
def siteRestrictionAdjunction (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    restrictModules.{u, u, u} X U ⊣
      modulePushforward (openSubspaceInclusion X U) :=
  ExtensionByZeroModules.jStarAdjunction U (structureSheafRing X)

/-- Restriction to an open subspace is pullback along the open immersion, since both are left
adjoint to pushforward. -/
def restrictModulesIsoPullback (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    restrictModules.{u, u, u} X U ≅
      modulePullback
        (openSubspaceInclusion X U) :=
  (siteRestrictionAdjunction X U).leftAdjointUniq
    (modulePullbackPushforwardAdjunction (openSubspaceInclusion X U))

/-- Restriction commutes with pullback: the pullback of a module along `f`, restricted to `f⁻¹(V)`,
is the pullback along `f|_{f⁻¹(V)}` of its restriction to `V`. -/
def restrictModulesPullbackCompIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    modulePullback f ⋙
        restrictModules.{u, u, u} X
          (preimageOpen f V) ≅
      restrictModules.{u, u, u} Y V ⋙
        modulePullback
          (restrictedMorphism f V) :=
  Functor.isoWhiskerLeft (modulePullback f)
      (restrictModulesIsoPullback X (preimageOpen f V)) ≪≫
    DCAG.DerivedPullback.Composition.modulePullbackComp
      (openSubspaceInclusion X (preimageOpen f V)) f ≪≫
    eqToIso (congrArg (fun m : restrictToOpen X (preimageOpen f V) ⟶ Y ↦ modulePullback m)
      (restrictedMorphism_comp_openSubspaceInclusion f V)) ≪≫
    (DCAG.DerivedPullback.Composition.modulePullbackComp (restrictedMorphism f V)
      (openSubspaceInclusion Y V)).symm ≪≫
    Functor.isoWhiskerRight (restrictModulesIsoPullback Y V).symm
      (modulePullback (restrictedMorphism f V))

/-- Pullback along `f|_{f⁻¹(V)}` is additive. -/
instance pullbackRestrictedMorphism_additive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) : (modulePullback (restrictedMorphism f V)).Additive :=
  modulePullback_additive _

/-- Restriction commutes with pullback, degreewise on complexes. -/
def restrictComplexPullbackIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) (P : CochainComplex (StrictlyPerfect.OXMod.{u} Y) ℤ) :
    restrictComplex
        (((modulePullback f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)
        (preimageOpen f V) ≅
      ((modulePullback
          (restrictedMorphism f V)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (restrictComplex P V) :=
  letI F : StrictlyPerfect.OXMod.{u, u} Y ⥤ StrictlyPerfect.OXMod.{u, u} X := modulePullback f
  letI G : StrictlyPerfect.OXMod.{u, u} (Y.restrict V.isOpenEmbedding) ⥤
      StrictlyPerfect.OXMod.{u, u} (X.restrict (preimageOpen f V).isOpenEmbedding) :=
    modulePullback (restrictedMorphism f V)
  haveI : F.Additive := modulePullback_additive f
  haveI : G.Additive := modulePullback_additive _
  letI e : F ⋙ restrictModules.{u, u, u} X (preimageOpen f V) ≅ restrictModules.{u, u, u} Y V ⋙ G :=
    restrictModulesPullbackCompIso f V
  (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app P

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
