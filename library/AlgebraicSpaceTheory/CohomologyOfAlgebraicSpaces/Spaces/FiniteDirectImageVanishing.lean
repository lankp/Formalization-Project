/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteDirectImageVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# Higher direct images along a finite morphism vanish

## References

* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be finite and `𝓕` quasi-coherent. Then `R^n f_* 𝓕 = 0` for `n > 0`. -/
@[stacks 07UH "the vanishing"]
theorem isZero_rightDerived_modulePushforward_of_isFinite_of_isQuasicoherent (f : X ⟶ Y)
    (hf : IsFinite B S hS f.hom) (G : Modules.{u, u} B S hS X.obj X.property)
    (hG : G.IsQuasicoherentOnSite) (n : ℕ) (hn : 0 < n) :
    have := hasInjectiveResolutions_modules B S hS X.obj X.property
    IsZero (((modulePushforward B S hS f).rightDerived n).obj G) :=
  isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS f
    hf.isAffineHom G hG n hn

end AlgebraicGeometry.Space
