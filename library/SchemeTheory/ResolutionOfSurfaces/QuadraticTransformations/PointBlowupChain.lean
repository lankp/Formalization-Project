/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/QuadraticTransformations/PointBlowupChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Proper schemes over Noetherian schemes

## Main results

* `DCAG.ResolutionOfSurfaces.isNoetherian_of_isProper_over_noetherian`: a scheme that is proper over
  a Noetherian scheme is Noetherian.

## References

* [Stacks Project, Tag 0AHI](https://stacks.math.columbia.edu/tag/0AHI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.ResolutionOfSurfaces

/-- A scheme that is proper over a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isProper_over_noetherian {A B : Scheme.{u}} [IsNoetherian B]
    (f : A ⟶ B) [IsProper f] : IsNoetherian A := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  constructor

end DCAG.ResolutionOfSurfaces
