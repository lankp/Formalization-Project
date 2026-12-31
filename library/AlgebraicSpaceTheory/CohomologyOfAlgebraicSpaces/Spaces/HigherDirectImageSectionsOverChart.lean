/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageSectionsOverChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# Cohomology and the sections of the higher direct images

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `F` a module on `X`. If the higher direct
images `R^q f_* F` have no higher cohomology on `Y`, then the Leray spectral sequence degenerates:
`H^n(X, F)` is the module of global sections of `R^n f_* F`. By étale base change, the same holds
over an étale chart `V` of `Y`.

## Main definitions

* `AlgebraicGeometry.Space.AcyclicHigherDirectImages`: the modules `R^q f_* F`, for `q ≥ 0`, have
  no higher cohomology.
* `AlgebraicGeometry.Space.globalSectionsRightDerivedIso`: the isomorphism `H^n(X, F) ≅ Γ(Y, R^n f_*
  F)`.
* `AlgebraicGeometry.Space.cohomologyChartIsoSectionsHigherDirectImage`: the isomorphism
  `H^q(V ×_Y X, F) ≅ Γ(V, R^q f_* F)`.

## Implementation notes

The cohomology of `X` is the right derived functor of `Γ(Y, f_* -)`.

## References

* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
* [Stacks Project, Tag 0733](https://stacks.math.columbia.edu/tag/0733)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The algebraic space given by an étale chart `V` of `Y`, as the target of the base change of a
morphism to `Y`. -/
noncomputable abbrev chartBaseChangeTarget (V : SmallEtale B S hS Y.1) :
    AlgebraicSpaces B S hS :=
  (SpacesEtale.toSpaces B S hS Y).obj ((comparisonFunctor B S hS Y).obj V)

/-! ### The degeneration of the Leray spectral sequence -/

/-- The modules `R^q f_* F`, for all `q ≥ 0`, have no higher cohomology on `Y`. -/
def AcyclicHigherDirectImages (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) : Prop :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  ∀ q : ℕ, DCAG.RightDerivedComp.acyclic (globalSectionsFunctor.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
    (((modulePushforward B S hS f).rightDerived q).obj F)

/-- Let `f : X ⟶ Y` be a morphism and `F` a module on `X` such that the modules `R^q f_* F` have no
higher cohomology on `Y`. The `n`-th right derived functor of `Γ(Y, f_* -)` at `F` is the module of
global sections of `R^n f_* F`. -/
def globalSectionsRightDerivedIso (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (hcoh : AcyclicHigherDirectImages B S hS f F) (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    ((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1
              Y.2).O))).rightDerived n).obj F ≅
      (globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).obj
        (((modulePushforward B S hS f).rightDerived n).obj F) :=
  have := enoughInjectives_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
  (injectiveResolution F).isoRightDerivedObj (modulePushforward B S hS f ⋙
      globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) n ≪≫
    DCAG.Cohomology.RightDerivedCoEdge.homologyIsoMapHomologyOfAcyclic
      (globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
      (DCAG.RightDerivedComp.mapCocomplex (modulePushforward B S hS f)
        (injectiveResolution F))
      (fun q ↦ acyclicPushforwardOfInjective B S hS f _ ((injectiveResolution F).injective q))
      (fun q ↦ DCAG.Cohomology.RightDerivedCoEdge.acyclic_of_iso _
        ((injectiveResolution F).isoRightDerivedObj (modulePushforward B S hS f) q) (hcoh q)) n ≪≫
    (globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).mapIso
      ((injectiveResolution F).isoRightDerivedObj (modulePushforward B S hS f) n).symm

/-! ### Sections over an étale chart -/

/-- Let `f : X ⟶ Y` be a morphism, `F` a module on `X` and `V` an étale chart of `Y` such that the
higher direct images of `F` along `V ×_Y X ⟶ V` have no higher cohomology on `V`. The cohomology of
`F` on `V ×_Y X` is the module of the sections of `R^q f_* F` over `V`. -/
def cohomologyChartIsoSectionsHigherDirectImage (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS Y.1) (q : ℕ)
    (hcoh : AcyclicHigherDirectImages B S hS (chartBaseChangeProjection B S hS f V)
      ((chartBaseChangeModulePullback B S hS f V).obj F)) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
      (chartBaseChangeSpace B S hS f V).2
    have := enoughInjectives_modules B S hS (chartBaseChangeTarget B S hS V).1
      (chartBaseChangeTarget B S hS V).2
    ((modulePushforward B S hS (chartBaseChangeProjection B S hS f V) ⋙
            globalSectionsFunctor.{u + 1, u, u, u}
              ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
                (chartBaseChangeTarget B S hS V).1
                (chartBaseChangeTarget B S hS V).2).O))).rightDerived q).obj
        ((chartBaseChangeModulePullback B S hS f V).obj F) ≅
      (globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
              (chartBaseChangeTarget B S hS V).1
            (chartBaseChangeTarget B S hS V).2).O))).obj
        ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
            (isEtale_chartToSpace B S hS Y V)).obj
          (((modulePushforward B S hS f).rightDerived q).obj F)) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
    (chartBaseChangeSpace B S hS f V).2
  have := enoughInjectives_modules B S hS (chartBaseChangeTarget B S hS V).1
    (chartBaseChangeTarget B S hS V).2
  globalSectionsRightDerivedIso B S hS (chartBaseChangeProjection B S hS f V)
      ((chartBaseChangeModulePullback B S hS f V).obj F) hcoh q ≪≫
    (globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
            (chartBaseChangeTarget B S hS V).1
          (chartBaseChangeTarget B S hS V).2).O))).mapIso
      ((moduleHigherPushforwardEtaleBaseChangeIso B S hS
        (chartBaseChangeInclusion B S hS f V) (chartBaseChangeProjection B S hS f V) f
        (chartToSpace B S hS Y V) (isPullback_chartBaseChangeInclusion B S hS f V)
        (isEtale_chartToSpace B S hS Y V) q).app F)

end AlgebraicGeometry.Space

end

end
