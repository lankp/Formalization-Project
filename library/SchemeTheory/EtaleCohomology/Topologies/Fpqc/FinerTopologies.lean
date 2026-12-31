/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/FinerTopologies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# Syntomic coverings are fppf and fpqc coverings

## References

* [Stacks Project, Tag 021N](https://stacks.math.columbia.edu/tag/021N)
* [Stacks Project, Tag 022C](https://stacks.math.columbia.edu/tag/022C)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Scheme

/-- Every syntomic covering is an fppf covering. -/
@[stacks 021N "syntomic coverings"]
theorem syntomicPrecoverage_le_fppfPrecoverage :
    Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u}) ≤ Scheme.fppfPrecoverage :=
  Scheme.precoverage_mono fun _ _ _ hf ↦ ⟨flat hf, locallyOfFinitePresentation hf⟩

/-- Every syntomic covering is an fpqc covering. -/
@[stacks 022C "syntomic coverings"]
theorem syntomicPrecoverage_le_fpqcPrecoverage :
    Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u}) ≤ Scheme.fpqcPrecoverage :=
  syntomicPrecoverage_le_fppfPrecoverage.trans Scheme.fppfPrecoverage_le_fpqcPrecoverage

end Scheme

end AlgebraicGeometry
