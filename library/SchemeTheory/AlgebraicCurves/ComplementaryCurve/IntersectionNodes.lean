/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/ComplementaryCurve/IntersectionNodes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Smooth.Regular
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.Equidimensional
public import Mathlib.Topology.JacobsonSpace
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Irreducible
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs

/-!
# Irreducible components through a point whose local ring is a domain

If the local ring of a scheme `X` at a point `x` is a domain, then only one irreducible component
of `X` passes through `x`.

## Main results

* `DCAG.Curves.irreducibleComponents_eq_of_stalkDomain`: two irreducible components through such a
  point coincide.

## References

* [Stacks Project, Tag 0E38](https://stacks.math.columbia.edu/tag/0E38)
-/

@[expose] public noncomputable section

open AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Curves

/-- Two irreducible components through a point `x` whose local ring is a domain coincide: both are
the closure of the image of the generic point of `Spec 𝒪_{X, x}`. -/
theorem irreducibleComponents_eq_of_stalkDomain {X : Scheme.{u}} {x : X}
    (hD : IsDomain (X.presheaf.stalk x)) {Z W : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (hxZ : x ∈ Z) (hxW : x ∈ W) : Z = W := by
  let ξ : Spec (X.presheaf.stalk x) := genericPoint _
  have key {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) :
      Z = closure {X.fromSpecStalk x ξ} := by
    obtain ⟨z, hz⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    obtain ⟨y, rfl⟩ : z ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hz.specializes hxZ
    refine hZ.eq_of_subset isIrreducible_singleton.closure ?_
    rw [← hz.def]
    exact ((genericPoint_specializes y).map (X.fromSpecStalk x).continuous).closure_subset
  exact (key hZ hxZ).trans (key hW hxW).symm

end DCAG.Curves

end
