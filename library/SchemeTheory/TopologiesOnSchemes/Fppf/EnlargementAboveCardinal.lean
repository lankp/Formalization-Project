/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/EnlargementAboveCardinal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings and proofs. It was changed by Pat
Lank in 2026.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CommonBigSites
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet

/-!
# Enlarging a big fppf site

A big fppf site contains another one if its cutoff and its bound on the coverings are at least as
large, since its coverings are all fppf coverings within these bounds.

## Main results

* `AlgebraicGeometry.BigFppfSite.isContained_of_le`.

## References

* [Stacks Project, Tag 022J](https://stacks.math.columbia.edu/tag/022J)
* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 03FO](https://stacks.math.columbia.edu/tag/03FO)
-/

@[expose] public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry.BigFppfSite

/-- An fppf covering of schemes below `κ` is one of schemes below `κ'`, for `κ ≤ κ'`. -/
theorem isFppfCovering_map_of_le {κ κ' : Cardinal.{u}}
    (hle : schemeSizeBelow κ ≤ schemeSizeBelow κ')
    (E : Covering.{u + 1, u, u + 1} (SchemeBelow κ)) (hE : IsFppfCovering E) :
    IsFppfCovering (κ := κ') ⟨(ObjectProperty.ιOfLE hle).obj E.1,
      E.2.map (ObjectProperty.ιOfLE hle)⟩ := by
  change E.2.presieve₀ ∈ Scheme.fppfPrecoverage.comap (schemeBelowInclusion κ) E.1 at hE
  change (E.2.map (ObjectProperty.ιOfLE hle)).presieve₀ ∈ Scheme.fppfPrecoverage.comap
    (schemeBelowInclusion κ') _
  simpa [Precoverage.mem_comap_iff, PreZeroHypercover.presieve₀, PreZeroHypercover.map,
    Presieve.map_ofArrows] using hE

/-- A big fppf site is contained in every one whose cutoff and bound on the coverings are at least
as large. -/
theorem isContained_of_le {B C : BigFppfSite.{u}} (hcut : B.cutoff ≤ C.cutoff)
    (hcov : B.coveringBound ≤ C.coveringBound) : IsContained (τ := .fppf) B C := by
  have hle : schemeSizeBelow B.cutoff ≤ schemeSizeBelow C.cutoff :=
    fun T hT ↦ lt_of_lt_of_le hT hcut
  exact ⟨hle, fun E hE ↦ ⟨isFppfCovering_map_of_le hle E hE.1, hE.2.trans hcov⟩⟩

end AlgebraicGeometry.BigFppfSite
