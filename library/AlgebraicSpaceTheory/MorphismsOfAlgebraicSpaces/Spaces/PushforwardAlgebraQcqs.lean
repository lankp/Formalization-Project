/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardAlgebraQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherence of the direct image algebra

## Main results

* `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra`,
  `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_qcqs`: the direct image of the
  structure sheaf along a quasi-compact, quasi-separated morphism is a quasi-coherent algebra.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The direct image of the structure sheaf along a quasi-compact, quasi-separated morphism of
algebraic spaces is a quasi-coherent algebra. -/
@[ega "IV 21.12.1" "more general"]
theorem isQuasicoherent_pushforwardAlgebra_of_qcqs (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    (pushforwardAlgebra B S hS (Over.mk f)).IsQuasicoherent := by
  rw [AlgebraSheaf.IsQuasicoherent, underlyingModule_pushforwardAlgebra]
  exact isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS f hfqc hfqs _
    (SheafOfModules.isQuasicoherentOnSite_unit (structureRingSheaf B S hS Y))

/-- The direct image algebra of a quasi-compact, quasi-separated algebraic space over `X` is
quasi-coherent. -/
@[ega "IV 21.12.1" "more general"]
theorem isQuasicoherent_pushforwardAlgebra (T : Over X)
    (hfqc : IsQuasiCompact B S hS T.hom.hom) (hfqs : IsQuasiSeparated B S hS T.hom.hom) :
    (pushforwardAlgebra B S hS T).IsQuasicoherent :=
  isQuasicoherent_pushforwardAlgebra_of_qcqs B S hS T.hom hfqc hfqs

end AlgebraicGeometry.Space

end
