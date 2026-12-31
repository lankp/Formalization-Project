/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ModuleSupportProperBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change of a module whose support is proper over the base

Let `X' = X ×_Y Y'` with `X ⟶ Y` locally of finite type, and let `F` be a quasi-coherent
`𝒪_X`-module of finite type. If the support of `F` is proper over `Y`, then the support of its
pullback to `X'` is proper over `Y'`.

## References

* [Stacks Project, Tag 0CZJ](https://stacks.math.columbia.edu/tag/0CZJ)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
* [Stacks Project, Tag 0CZF](https://stacks.math.columbia.edu/tag/0CZF)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X' = X ×_Y Y'` with `X ⟶ Y` locally of finite type, and let `F` be a quasi-coherent
`𝒪_X`-module of finite type. If the support of `F` is proper over `Y`, then the support of its
pullback to `X'` is proper over `Y'`. -/
@[stacks 0CZJ]
theorem isProperOver_supportOfSheaf_modulePullback {X' X Y' Y : AlgebraicSpaces B S hS}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (hft : SheafOfModules.IsFiniteTypeOnSite F)
    (hproper : IsProperOver B S hS X.property Y.property f.hom hf
      (supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F))
      (letI := hft; isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.property F)) :
    IsProperOver B S hS X'.property Y'.property f'.hom
      ((isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hf)
      (supportOfSheaf B S hS X'.1
        ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g').obj F)))
      (isClosed_supportOfSheaf_modulePullback B S hS g' F hft) :=
  isProperOver_of_subset B S hS X'.property Y'.property f'.hom
    ((isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hf)
    (supportOfSheaf B S hS X'.1
      ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g').obj F)))
    (pointsMap B S hS X'.1 g'.hom ⁻¹'
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F))
    (isClosed_supportOfSheaf_modulePullback B S hS g' F hft)
    (isClosed_preimage_pointsMap B S hS X'.property X.property g'.hom
      (let := hft; isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.property F))
    (supportOfSheaf_modulePullback_subset_preimage B S hS g' F)
    (isProperOver_preimage B S hS sq hf
      (supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F))
      (let := hft; isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.property F)
      hproper)

end AlgebraicGeometry.Space

end
