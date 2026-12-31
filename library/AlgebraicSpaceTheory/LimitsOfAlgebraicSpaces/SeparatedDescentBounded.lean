/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedDescentBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Sizes of products in the big fppf site

Bounds for the size of a product in the big fppf site, and the limits that the underlying-scheme
functor preserves when one cardinal below the cutoff bounds the objects of the diagram.

## Main results

* `AlgebraicGeometry.Space.size_toScheme_obj_prod_le`: the size of the underlying scheme of a
  product in the big fppf site of `S` is at most the maximum of the sizes of the two factors.

## References

* [Stacks Project, Tag 084V](https://stacks.math.columbia.edu/tag/084V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Sizes of products of the site -/

/-- The size of the underlying scheme of a product in the big fppf site of `S` is at most the
maximum of the sizes of the two factors. -/
theorem size_toScheme_obj_prod_le (Z W : BigFppfOver B S hS) :
    ((BigFppfOver.toScheme B S hS).obj (Z ⨯ W)).size ≤
      max ((BigFppfOver.toScheme B S hS).obj Z).size
        ((BigFppfOver.toScheme B S hS).obj W).size := by
  have hterm : IsTerminal (Over.mk (𝟙 (B.obj hS))) := Over.mkIdTerminal
  have hpb := (IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd Z W) hterm).map
    (BigFppfOver.toScheme B S hS)
  exact (Scheme.size_congr hpb.isoPullback).trans_le (Scheme.size_pullback_le _ _)

section Descent

end Descent

end AlgebraicGeometry.Space

end
