/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDirectImageAlgebraQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMap

/-!
# The direct image of the structure sheaf along an affine morphism

## Main results

* `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_isAffineHom`: the direct image of
  the structure sheaf along an affine morphism is a quasi-coherent algebra.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of the structure sheaf along an affine morphism to `X` is a quasi-coherent
$\mathcal{O}_X$-algebra. -/
theorem isQuasicoherent_pushforwardAlgebra_of_isAffineHom {X : AlgebraicSpaces B S hS}
    (T : Over X) (hT : IsAffineHom B S hS T.hom.hom) :
    (pushforwardAlgebra B S hS T).IsQuasicoherent := by
  have h : (pushforwardAlgebra B S hS T).underlyingModule =
      (modulePushforward B S hS T.hom).obj
        (SheafOfModules.unit (structureRingSheaf B S hS T.left)) :=
    underlyingModule_pushforwardAlgebra B S hS T.hom
  rw [AlgebraSheaf.IsQuasicoherent, h]
  exact isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS T.hom hT _
    (SheafOfModules.isQuasicoherentOnSite_unit (structureRingSheaf B S hS T.left))

end AlgebraicGeometry.Space

end
