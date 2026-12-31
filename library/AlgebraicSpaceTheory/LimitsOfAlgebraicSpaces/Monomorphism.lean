/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/Monomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Isomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Descent of monomorphisms in a limit of algebraic spaces

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms, and
`f₀ : X₀ ⟶ Y₀` a morphism of quasi-compact and quasi-separated algebraic spaces over a stage `B₀`.
If `f₀` is locally of finite type and its base change to `B` is a monomorphism, so is its base
change to some `B_i`.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation.diagonal`: the same limit with the diagonal of
  `f₀` in place of `f₀`.

## Main results

* `exists_mono_mapAt_of_siteContainsBaseChangeLimits`, in the namespace
  `AlgebraicGeometry.Space.MorphismDescentSituation`

## References

* [Stacks Project, Tag 07SM](https://stacks.math.columbia.edu/tag/07SM)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- The limit of `D` with the diagonal `X₀ ⟶ X₀ ×_{Y₀} X₀` of `f₀` as the morphism over `B₀`. -/
@[expose, simps! base initial map₀]
noncomputable def diagonal : MorphismDescentSituation B S hS I where
  __ := D
  target₀ := pullback D.map₀ D.map₀
  targetToBase := pullback.fst D.map₀ D.map₀ ≫ D.sourceToBase
  map₀ := pullback.diagonal D.map₀
  map₀_over := pullback.diagonal_fst_assoc ..
  target₀_isAlgebraicSpace := isAlgebraicSpace_pullback B S hS D.map₀ D.map₀
    D.source₀_isAlgebraicSpace D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace
  target₀_quasiCompact := isQuasiCompactSpace_pullback B S hS D.map₀ D.map₀
    D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace D.source₀_quasiCompact
    D.source₀_quasiCompact D.target₀_quasiSeparated
  target₀_quasiSeparated := isAbsolutelyQuasiSeparated_pullback B S hS D.map₀ D.map₀
    D.source₀_isAlgebraicSpace D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace
    D.source₀_quasiSeparated D.source₀_quasiSeparated

/-- Let `f₀` be locally of finite type and let the limits of the affine charts of the `B_i` lie in
the site.  If the base change of `f₀` to `B = lim B_i` is a monomorphism, so is its base change to
some `B_i`. -/
@[stacks 07SM, sga "3 VIB 10.1" "partial"]
theorem exists_mono_mapAt_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) (hf : Mono D.mapLimit)
    (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) :
    ∃ (i : I) (hi : D.initial ≤ i), Mono (D.mapAt i hi) := by
  have hlim : IsIso D.diagonal.mapLimit :=
    (isIso_baseChange_diagonal_iff B S hS D.sourceToBase D.targetToBase
      (limit.π D.base (op D.initial)) D.map₀ D.map₀_over D.mapLimit
      D.mapLimit_fst D.mapLimit_snd).2 ((pullback.isIso_diagonal_iff D.mapLimit).2 hf)
  obtain ⟨i, hi, h⟩ := D.diagonal.exists_isIso_mapAt_of_siteContainsBaseChangeLimits hconv hlim
    (isLocallyOfFinitePresentation_pullbackDiagonal B S hS D.map₀
      D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace hf₀)
  exact ⟨i, hi, (pullback.isIso_diagonal_iff (D.mapAt i hi)).1 <|
    (isIso_baseChange_diagonal_iff B S hS D.sourceToBase D.targetToBase
      (D.baseAtToInitial i hi) D.map₀ D.map₀_over (D.mapAt i hi)
      (D.mapAt_fst i hi) (D.mapAt_snd i hi)).1 h⟩

end AlgebraicGeometry.Space.MorphismDescentSituation
