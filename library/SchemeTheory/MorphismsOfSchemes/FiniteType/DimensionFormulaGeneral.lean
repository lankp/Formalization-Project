/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionFormulaGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Std.Tactic.BVDecide.Normalize.Prop
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.Topology.Irreducible.GenericPoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Primes and points of an affine open

## Main results

* `AlgebraicGeometry.mem_of_fromSpec`: the point given by a prime of the ring of an affine open lies
  in the open.
* `AlgebraicGeometry.primeIdealOf_fromSpec`: the prime given by this point is the given prime.

## References

* [Stacks Project, Tag 01J7](https://stacks.math.columbia.edu/tag/01J7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The point given by a prime of the ring of an affine open lies in the open. -/
theorem mem_of_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (r : PrimeSpectrum Γ(X, U)) : hU.fromSpec r ∈ U := by
  have hmem : hU.fromSpec r ∈ Set.range hU.fromSpec.base := ⟨r, rfl⟩
  rwa [hU.range_fromSpec] at hmem

/-- The prime of the point given by a prime of the ring of an affine open is that prime. -/
theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (r : PrimeSpectrum Γ(X, U)) :
    hU.primeIdealOf ⟨hU.fromSpec r, mem_of_fromSpec hU r⟩ = r :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)

end AlgebraicGeometry

end
