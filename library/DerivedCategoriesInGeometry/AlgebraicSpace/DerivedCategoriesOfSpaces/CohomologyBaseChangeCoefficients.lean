/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeCoefficients.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafDirectImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesId
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Coefficients for cohomology and base change: modules placed in degree zero

Let `f : X ⟶ Y` be a morphism of algebraic spaces. Cohomology and base change (Stacks 0A1P) takes a
bounded complex `G` of `𝒪_X`-modules whose terms are of finite presentation, flat over `Y` and of
support proper over `Y`. These conditions hold for `𝒪_X` placed in degree zero when `f` is proper
and flat.

## Main results

* `AlgebraicGeometry.Space.hasProperSupport_of_isProper_of_isClosed_support`: for proper `f`, every
  abelian sheaf with closed support has support proper over `Y`.
* `AlgebraicGeometry.Space.isFlatOver_structureSheafModule`: for flat `f`, `𝒪_X` is flat over
  `Y`.
* `𝒪_X` is of finite presentation by the instance
  `DCAG.SheafOfModules.Site.unit_isFinitePresentation`, since
  `AlgebraicGeometry.Space.structureSheafModule` is an abbreviation of `SheafOfModules.unit`.
* `AlgebraicGeometry.Space.isFlatOver_of_isZero`,
  `AlgebraicGeometry.Space.isFinitePresentation_of_isZero`:
  the zero terms of a module placed in degree zero satisfy the conditions.

## References

* [Stacks Project, Tag 0A1P](https://stacks.math.columbia.edu/tag/0A1P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- For a proper morphism `f : X ⟶ Y`, an abelian sheaf on `X` with closed support has support
proper over `Y`. -/
theorem hasProperSupport_of_isProper_of_isClosed_support (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (hft : IsLocallyOfFiniteType B S hS f.hom)
    (F : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{v})
    (hF : IsClosed (supportOfSheaf B S hS X.1 F)) :
    HasProperSupport B S hS X.2 Y.2 f.hom hft F :=
  ⟨hF, isProperOver_of_isProper B S hS X.2 Y.2 f.hom hft hf _ hF⟩

/-- For a proper morphism `f : X ⟶ Y`, the structure sheaf of `X` has support proper over `Y`. -/
theorem hasProperSupport_structureSheafModule (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (hft : IsLocallyOfFiniteType B S hS f.hom) :
    HasProperSupport B S hS X.2 Y.2 f.hom hft
      ((SheafOfModules.toSheaf _).obj (structureSheafModule B S hS X)) :=
  hasProperSupport_of_isProper_of_isClosed_support B S hS f hf hft _
    ((supportOfSheaf_structureSheafModule B S hS X).symm ▸ isClosed_univ)

/-- For a flat morphism `f : X ⟶ Y`, the structure sheaf of `X` is flat over `Y`. -/
theorem isFlatOver_structureSheafModule (f : X ⟶ Y) (hfl : IsFlat B S hS f.hom) :
    IsFlatOver B S hS X.2 f.hom (structureSheafModule B S hS X) :=
  (isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f _).2
    ((isFlat_iff_forall_isFlatOverAtGeometricPoint_structureSheafModule B S hS f).1 hfl)

/-- A zero `𝒪_X`-module is flat over `Y`. -/
theorem isFlatOver_of_isZero (f : X ⟶ Y) {M : Modules.{u, u} B S hS X.1 X.2} (hM : IsZero M) :
    IsFlatOver B S hS X.2 f.hom M := by
  have := SheafOfModules.IsQuasicoherentOnSite.of_isZero hM
  refine (isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f M).2 fun x ↦ ?_
  have : Subsingleton (geometricModuleStalk B S hS X x M) := by
    rw [← not_nontrivial_iff_subsingleton, nontrivial_geometricModuleStalk_iff]
    rintro ⟨N, s, hs⟩
    have : Subsingleton (M.val.obj (Opposite.op N.chart)) :=
      ModuleCat.isZero_iff_subsingleton.1
        ((SheafOfModules.evaluation _ (Opposite.op N.chart)).map_isZero hM)
    exact hs (by rw [Subsingleton.elim s 0, map_zero])
  unfold IsFlatOverAtGeometricPoint
  infer_instance

/-- A zero `𝒪_X`-module is of finite presentation. -/
theorem isFinitePresentation_of_isZero {M : Modules.{u, u} B S hS X.1 X.2} (hM : IsZero M) :
    M.IsFinitePresentation :=
  have h := DCAG.SheafOfModules.LocalCokernel.isFinitePresentation_cokernel
    (smallEtaleRingedSite B S hS X.1 X.2) (𝟙 (structureSheafModule B S hS X))
  (SheafOfModules.isFinitePresentation _).prop_of_iso
    ((isZero_cokernel_of_epi (𝟙 (structureSheafModule B S hS X))).iso hM) h

end AlgebraicGeometry.Space
