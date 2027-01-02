/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/ProjectionDisplay.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.LeftTensorNotation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaLocalStrictlyPerfect

/-!
# The projection formula for a Fourier-Mukai functor

Let `K` be a kernel on `X ×_S Y`, `ℰ` a module on `X` and `𝒢` a module on `Y` that is perfect in
degree zero. Then `Φ_K(ℰ) ⊗^𝐋 𝒢 ≅ R pr_{2,*}((L pr_1^*ℰ ⊗^𝐋 K) ⊗^𝐋 L pr_2^*𝒢)` ([Stacks, Tag 0G0E],
in the proof).

## Main definitions

* `AlgebraicGeometry.pushforwardSndTensorSingleIsoOfIsPerfect`:
  `R pr_{2,*}E ⊗^𝐋 𝒢 ≅ R pr_{2,*}(E ⊗^𝐋 L pr_2^*𝒢)`.
* `AlgebraicGeometry.fourierMukaiTensorSingleIsoOfIsPerfect`: the isomorphism for `Φ_K(ℰ)`.

## Main results

* `AlgebraicGeometry.isPerfect_single_of_isFiniteLocallyFree`: a finite locally free module is
  perfect in degree zero.

## References

* [Stacks Project, Tag 0B54](https://stacks.math.columbia.edu/tag/0B54)
* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The map `R pr_{2,*}E ⊗^𝐋 𝒢[0] ⟶ R pr_{2,*}(E ⊗^𝐋 L pr_2^*𝒢[0])` of the projection formula is an
isomorphism if `𝒢[0]` is perfect [Stacks, Tag 0B54]. -/
theorem isIso_dprojectionRight_snd_single_of_isPerfect
    (E : DerivedCategory (Limits.pullback f g).Modules) (G : Y.Modules)
    (hG : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((DerivedCategory.singleFunctor Y.Modules 0).obj G)) :
    IsIso ((dprojectionFormulaRight (Limits.pullback.snd f g) E).app
      ((DerivedCategory.singleFunctor Y.Modules 0).obj G)) :=
  DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isPerfect
    (Limits.pullback.snd f g).toLRSHom.toShHom E _ hG

/-- `R pr_{2,*}E ⊗^𝐋 𝒢[0] ≅ R pr_{2,*}(E ⊗^𝐋 L pr_2^*𝒢[0])` if `𝒢[0]` is perfect. -/
def pushforwardSndTensorSingleIsoOfIsPerfect
    (E : DerivedCategory (Limits.pullback f g).Modules) (G : Y.Modules)
    (hG : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((DerivedCategory.singleFunctor Y.Modules 0).obj G)) :
    (dtenLeft Y ((derivedPushforward (Limits.pullback.snd f g)).obj E)).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj G) ≅
      (derivedPushforward (Limits.pullback.snd f g)).obj
        ((dtenLeft (Limits.pullback f g) E).obj
          ((derivedPullback (Limits.pullback.snd f g)).obj
            ((DerivedCategory.singleFunctor Y.Modules 0).obj G))) :=
  haveI := isIso_dprojectionRight_snd_single_of_isPerfect f g E G hG
  asIso ((dprojectionFormulaRight (Limits.pullback.snd f g) E).app
    ((DerivedCategory.singleFunctor Y.Modules 0).obj G))

/-- `Φ_K(ℰ[0]) ⊗^𝐋 𝒢[0] ≅ R pr_{2,*}((L pr_1^*ℰ[0] ⊗^𝐋 K) ⊗^𝐋 L pr_2^*𝒢[0])` if `𝒢[0]` is perfect.
On a regular scheme this applies to modules with zero-dimensional support [Stacks, Tag 0G0E]. -/
def fourierMukaiTensorSingleIsoOfIsPerfect (K : DerivedCategory (Limits.pullback f g).Modules)
    (E : X.Modules) (G : Y.Modules)
    (hG : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((DerivedCategory.singleFunctor Y.Modules 0).obj G)) :
    (dtenLeft Y ((fourierMukai f g K).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj E))).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj G) ≅
      (derivedPushforward (Limits.pullback.snd f g)).obj
        ((dtenLeft (Limits.pullback f g)
            (((derivedTensor (Limits.pullback f g)).flip.obj K).obj
              ((derivedPullback (Limits.pullback.fst f g)).obj
                ((DerivedCategory.singleFunctor X.Modules 0).obj E)))).obj
          ((derivedPullback (Limits.pullback.snd f g)).obj
            ((DerivedCategory.singleFunctor Y.Modules 0).obj G))) :=
  pushforwardSndTensorSingleIsoOfIsPerfect f g
    (((derivedTensor (Limits.pullback f g)).flip.obj K).obj
      ((derivedPullback (Limits.pullback.fst f g)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj E))) G hG

/-- A finite locally free module in degree zero is perfect. -/
theorem isPerfect_single_of_isFiniteLocallyFree (G : Y.Modules)
    (hG : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((DerivedCategory.singleFunctor Y.Modules 0).obj G) :=
  isPerfect_singleFunctor_of_isFiniteLocallyFree Y G
    ((DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry G).2 hG)

end AlgebraicGeometry
