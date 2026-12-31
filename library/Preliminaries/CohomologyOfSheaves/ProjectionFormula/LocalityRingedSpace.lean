/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/LocalityRingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.Pushout.AffineGluing
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Isomorphisms of modules on a ringed space are local

The projection formula `f_* 𝒢 ⊗ ℋ ≅ f_*(𝒢 ⊗ f^* ℋ)` for a finite locally free module `ℋ`
([Stacks, Tag 01E8]) is local on the target. This file proves that isomorphisms of modules are
local, and that restriction to an open of the target is compatible with direct and inverse images.

## Main definitions

* `DCAG.AffineProjectionFormula.moduleRestrictionIsoPullback`: the restriction to an open subspace
  is the inverse image along its inclusion.
* `DCAG.AffineProjectionFormula.pullbackRestrictSquareIsoRingedSpace`: the inverse image commutes
  with restriction to an open.

## Main results

* `DCAG.AffineProjectionFormula.isIso_of_isIso_moduleRestriction`: a morphism of modules that is an
  isomorphism on each member of an open cover is an isomorphism.
* `DCAG.AffineProjectionFormula.isIso_moduleRestriction_pullback_map`,
  `DCAG.AffineProjectionFormula.isIso_moduleRestriction_pushforward_map`: if a morphism is an
  isomorphism over an open of the target, then so are its inverse and direct image.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.Cohomology
open DCAG.Cohomology.HigherDirectImage
open scoped CategoryTheory.Prod

namespace DCAG.AffineProjectionFormula

universe u

/-! ### Restriction to an open subspace of a ringed space -/

section Restriction

variable (X : AlgebraicGeometry.RingedSpace.{u, u}) (V : Opens (X : TopCat))

/-- The restriction of modules to an open subspace is the inverse image along its inclusion: both
are left adjoint to the direct image. -/
def moduleRestrictionIsoPullback :
    moduleRestriction X V ≅ pullbackFunctor (openSubspaceInclusion X V) :=
  DCAG.Cohomology.RelativeMayerVietoris.modulePullbackOpenInclusionIso X V

/-- The restriction of a morphism of modules to an open subspace is an isomorphism if and only if
its inverse image is. -/
theorem isIso_moduleRestriction_map_iff
    {M N : SheafOfModules.{u} (structureRingSheaf X)} (φ : M ⟶ N) :
    IsIso ((moduleRestriction X V).map φ) ↔
      IsIso ((pullbackFunctor (openSubspaceInclusion X V)).map φ) :=
  ⟨fun h ↦ isIso_functor_map_of_natIso (moduleRestrictionIsoPullback X V).symm _ h,
    fun h ↦ isIso_functor_map_of_natIso (moduleRestrictionIsoPullback X V) _ h⟩

/-- The canonical morphism from a module to the direct image of its restriction to an open subspace.
It is reducible since it only abbreviates the unit of an adjunction. -/
abbrev moduleRestrictUnit (M : SheafOfModules.{u} (structureRingSheaf X)) :
    M ⟶ (pushforwardFunctor (openSubspaceInclusion X V)).obj ((moduleRestriction X V).obj M) :=
  (ExtensionByZeroModules.jStarAdjunction V (structureRingSheaf X)).unit.app M

/-- The morphism `moduleRestrictUnit` is an isomorphism on the open subspace. -/
theorem isIso_moduleRestriction_moduleRestrictUnit
    (M : SheafOfModules.{u} (structureRingSheaf X)) :
    IsIso ((moduleRestriction X V).map (moduleRestrictUnit X V M)) :=
  isIso_map_unit_of_isIso_counit
    (ExtensionByZeroModules.jStarAdjunction V (structureRingSheaf X)) M inferInstance

end Restriction

/-! ### Isomorphisms are local -/

section Locality

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- A morphism of modules on a ringed space whose restriction to each member of an open cover is an
isomorphism is an isomorphism. -/
theorem isIso_of_isIso_moduleRestriction {ι : Type*} (U : ι → Opens (X : TopCat))
    (hU : iSup U = ⊤) {M N : SheafOfModules.{u} (structureRingSheaf X)} (φ : M ⟶ N)
    (h : ∀ i, IsIso ((moduleRestriction X (U i)).map φ)) :
    IsIso φ :=
  DCAG.Cohomology.isIso_of_isIso_jStar_map_of_iSup_eq_top (structureRingSheaf X) U hU φ h

end Locality

/-! ### Restriction to an open of the target -/

section Transports

variable {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (f : Z ⟶ X) (V : Opens (X : TopCat))

/-- The restriction to `f ⁻¹ V` of the inverse image along `f` is the inverse image along `f ∣_ V`
of the restriction to `V`. -/
def pullbackRestrictSquareIsoRingedSpace :
    pullbackFunctor f ⋙ pullbackFunctor (openSubspaceInclusion Z (preimageOpen f V)) ≅
      pullbackFunctor (openSubspaceInclusion X V) ⋙
        pullbackFunctor (restrictedMorphism f V) :=
  (modulePullbackComp (openSubspaceInclusion Z (preimageOpen f V)) f).symm ≪≫
    modulePullbackCongr (restrictedMorphism_comp_openSubspaceInclusion f V) ≪≫
    modulePullbackComp (restrictedMorphism f V) (openSubspaceInclusion X V)

/-- If `P ≅ G ⋙ K` and `G` sends `k` to an isomorphism, then so does `P`. -/
private theorem isIso_map_of_natIso_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {P : C ⥤ E} {G : C ⥤ D} {K : D ⥤ E} (θ : P ≅ G ⋙ K) {A B : C} (k : A ⟶ B)
    (hk : IsIso (G.map k)) : IsIso (P.map k) :=
  isIso_functor_map_of_natIso θ k (Functor.map_isIso K _)

/-- If the restriction of `k` to `V` is an isomorphism, then so is the restriction of `f^* k` to
`f ⁻¹ V`. -/
theorem isIso_moduleRestriction_pullback_map
    {H H' : SheafOfModules.{u} (structureRingSheaf X)} (k : H ⟶ H')
    (hk : IsIso ((moduleRestriction X V).map k)) :
    IsIso ((moduleRestriction Z (preimageOpen f V)).map ((pullbackFunctor f).map k)) :=
  (isIso_moduleRestriction_map_iff Z (preimageOpen f V) _).mpr
    (isIso_map_of_natIso_comp (pullbackRestrictSquareIsoRingedSpace f V) k
      ((isIso_moduleRestriction_map_iff X V k).mp hk))

/-- If the restriction of `m` to `f ⁻¹ V` is an isomorphism, then so is the restriction of `f_* m`
to `V`. -/
theorem isIso_moduleRestriction_pushforward_map
    {M N : SheafOfModules.{u} (structureRingSheaf Z)} (m : M ⟶ N)
    (hm : IsIso ((moduleRestriction Z (preimageOpen f V)).map m)) :
    IsIso ((moduleRestriction X V).map ((pushforwardFunctor f).map m)) :=
  isIso_map_of_natIso_comp (modulePushforwardRestrictIso f V).symm m hm

end Transports

end DCAG.AffineProjectionFormula

end
