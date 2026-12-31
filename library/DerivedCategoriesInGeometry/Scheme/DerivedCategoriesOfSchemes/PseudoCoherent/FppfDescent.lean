/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FppfDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatSurjectiveDescent
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension

/-!
# Derived pullback along a flat morphism and restriction to opens

Let `f : Y ⟶ X` be a flat morphism of ringed spaces that maps an open `V` of `Y` into an open `U` of
`X`, and let `g : V ⟶ U` be the restriction, also flat. Then `Lg^*(E|_U) ≅ (Lf^*E)|_V` for `E` in
`D(𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.restrictPullbackSquareIso`
* `AlgebraicGeometry.RingedSpace.derivedPullbackQIso`
* `AlgebraicGeometry.RingedSpace.derivedPullbackRestrictIso`

## Main results

* `DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom`

## References

* [Stacks Project, Tag 09UF](https://stacks.math.columbia.edu/tag/09UF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TopologicalSpace DCAG.Cohomology.HigherDirectImage
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe w u v

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u, u}}

/-! ### Restriction and pullback across a square of open immersions -/

/-- Pullback along a morphism of open subspaces is additive. -/
public instance pullbackBetweenOpenSubspaces_additive {U : Opens X.carrier}
    {V : Opens Y.carrier} (g : restrictToOpen Y V ⟶ restrictToOpen X U) :
    (modulePullback g).Additive :=
  modulePullback_additive g

/-- Restriction to an open followed by pullback is additive. -/
public theorem restrictCompPullback_additive (U : Opens X.carrier) (V : Opens Y.carrier)
    (g : restrictToOpen Y V ⟶ restrictToOpen X U) :
    (restrictModules.{u, u} X U ⋙ modulePullback g).Additive :=
  @Functor.instAdditiveComp _ _ _ _ _ _ (restrictModules.{u, u} X U)
    (restrictModules_additive X U) _ _ _ (modulePullback g) (modulePullback_additive g)

/-- Pullback followed by restriction to an open is additive. -/
public theorem pullbackCompRestrict_additive (f : Y ⟶ X) (V : Opens Y.carrier) :
    (modulePullback f ⋙ restrictModules.{u, u} Y V).Additive :=
  @Functor.instAdditiveComp _ _ _ _ _ _ (modulePullback f) (modulePullback_additive f) _ _ _
    (restrictModules.{u, u} Y V) (restrictModules_additive Y V)

variable [∀ (Z : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}),
  HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- Pullback along a morphism of open subspaces has a left derived functor. -/
public instance hasLeftDerivedFunctor_pullbackOnHomotopy_openSubspaces {U : Opens X.carrier}
    {V : Opens Y.carrier} (g : restrictToOpen Y V ⟶ restrictToOpen X U) :
    (pullbackOnHomotopy g).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing (restrictToOpen X U)))
        (ComplexShape.up ℤ)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy g

/-- For a commutative square of `f : Y ⟶ X`, `g : V ⟶ U` and the inclusions of the opens `U` and
`V`, the isomorphism `g^*(M|_U) ≅ (f^*M)|_V`, natural in `M`. -/
public def restrictPullbackSquareIso (f : Y ⟶ X) (U : Opens X.carrier) (V : Opens Y.carrier)
    (g : restrictToOpen Y V ⟶ restrictToOpen X U)
    (hsq : g ≫ openSubspaceInclusion X U = openSubspaceInclusion Y V ≫ f) :
    restrictModules.{u, u} X U ⋙ modulePullback g ≅
      modulePullback f ⋙ restrictModules.{u, u} Y V :=
  Functor.isoWhiskerRight (KFlatDerivedPullback.restrictModulesIsoPullback X U)
      (modulePullback g) ≪≫
    DCAG.DerivedPullback.Composition.modulePullbackComp g (openSubspaceInclusion X U) ≪≫
    eqToIso (congrArg (fun m : restrictToOpen Y V ⟶ X ↦ modulePullback m) hsq) ≪≫
    (DCAG.DerivedPullback.Composition.modulePullbackComp
      (openSubspaceInclusion Y V) f).symm ≪≫
    Functor.isoWhiskerLeft (modulePullback f)
      (KFlatDerivedPullback.restrictModulesIsoPullback Y V).symm

/-- The isomorphism `restrictPullbackSquareIso` on complexes. -/
public def restrictComplexPullbackSquareIso (f : Y ⟶ X) (U : Opens X.carrier)
    (V : Opens Y.carrier) (g : restrictToOpen Y V ⟶ restrictToOpen X U)
    (hsq : g ≫ openSubspaceInclusion X U = openSubspaceInclusion Y V ≫ f)
    (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    ((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (restrictComplex K U) ≅
      restrictComplex
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) V :=
  (@NatIso.mapHomologicalComplex ℤ _ _ _ _ _ _ _ _
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
      (restrictCompPullback_additive U V g))
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
      (pullbackCompRestrict_additive f V))
    (restrictPullbackSquareIso f U V g hsq) (ComplexShape.up ℤ)).app K

/-! ### The derived pullback along a flat morphism -/

/-- For a flat morphism `f`, the derived pullback of a complex is its termwise pullback. -/
public def derivedPullbackQIso (f : Y ⟶ X) (hf : AlgebraicGeometry.IsFlat f)
    (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    (derivedPullback f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  letI : PreservesFiniteLimits (modulePullback f) :=
    preservesFiniteLimits_modulePullback_of_isFlat f hf
  letI : PreservesFiniteColimits (modulePullback f) := preservesFiniteColimits_modulePullback f
  (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso f).app (DerivedCategory.Q.obj K) ≪≫
    ((modulePullback f).mapDerivedCategoryFactors).app K

/-- For a commutative square of flat morphisms `f : Y ⟶ X`, `g : V ⟶ U` and the inclusions of the
opens `U` and `V`, the isomorphism `Lg^*(E|_U) ≅ (Lf^*E)|_V`. -/
public def derivedPullbackRestrictIso (f : Y ⟶ X) (hf : AlgebraicGeometry.IsFlat f)
    (U : Opens X.carrier) (V : Opens Y.carrier)
    (g : restrictToOpen Y V ⟶ restrictToOpen X U) (hg : AlgebraicGeometry.IsFlat g)
    (hsq : g ≫ openSubspaceInclusion X U = openSubspaceInclusion Y V ≫ f)
    (E : DerivedCategory (OXMod.{u, u} X)) :
    (derivedPullback g).obj ((derivedRestrictModules X U).obj E) ≅
      (derivedRestrictModules Y V).obj ((derivedPullback f).obj E) :=
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := Functor.objObjPreimageIso DerivedCategory.Q E
  (derivedPullback g).mapIso ((derivedRestrictModules X U).mapIso e.symm) ≪≫
    (derivedPullback g).mapIso (derivedRestrictModulesObjQIso X U K) ≪≫
    derivedPullbackQIso g hg (restrictComplex K U) ≪≫
    DerivedCategory.Q.mapIso (restrictComplexPullbackSquareIso f U V g hsq K) ≪≫
    (derivedRestrictModulesObjQIso Y V
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
    (derivedRestrictModules Y V).mapIso (derivedPullbackQIso f hf K).symm ≪≫
    (derivedRestrictModules Y V).mapIso ((derivedPullback f).mapIso e)

end AlgebraicGeometry.RingedSpace

namespace DCAG.Cohomology.PseudoCoherence.FlatDescent

open AlgebraicGeometry.RingedSpace

variable {X Y : Scheme.{u}}

/-! ### Flat morphisms of schemes and their restrictions -/

/-- A flat morphism of schemes is flat as a morphism of ringed spaces. -/
public theorem isFlat_toShHom (f : Y ⟶ X) [Flat f] :
    AlgebraicGeometry.IsFlat f.toLRSHom.toShHom := fun x ↦ Flat.stalkMap f x

/-- The restriction `f⁻¹(U) ⟶ U` of a surjective morphism of schemes is surjective. -/
public instance surjective_morphismRestrict (f : Y ⟶ X) [Surjective f] (U : X.Opens) :
    Surjective (f ∣_ U) :=
  IsZariskiLocalAtTarget.restrict ‹_› U

/-- The restriction `f.resLE U V` followed by the inclusion of `U` is the inclusion of `V` followed
by `f`, as morphisms of ringed spaces. -/
public theorem resLE_square (f : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (hVU : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V hVU).toLRSHom.toShHom ≫ openSubspaceInclusion X.toRingedSpace U =
      openSubspaceInclusion Y.toRingedSpace V ≫ f.toLRSHom.toShHom :=
  congrArg (fun h : V.toScheme ⟶ X ↦ h.toLRSHom.toShHom) (f.resLE_comp_ι hVU)

end DCAG.Cohomology.PseudoCoherence.FlatDescent

end
