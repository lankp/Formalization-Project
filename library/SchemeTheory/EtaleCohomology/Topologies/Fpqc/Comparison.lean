/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Preliminaries.Tags.StacksAttribute

/-!
# The Zariski and the fppf topology are coarser than the fpqc topology

Both comparisons are Mathlib's; this file has their tags.

## References

* [Stacks Project, Tag 03O4](https://stacks.math.columbia.edu/tag/03O4)
-/

add_to_stacks 03O4 "Zariski topology" AlgebraicGeometry.Scheme.zariskiTopology_le_fpqcTopology
add_to_stacks 03O4 "fppf topology" AlgebraicGeometry.Scheme.fppfTopology_le_fpqcTopology
add_to_sga "3 IV 6.3" "(fpqc) ≥ (Zar)" AlgebraicGeometry.Scheme.zariskiTopology_le_fpqcTopology
add_to_sga "3 IV 6.3" "(fpqc) ≥ (fppf)" AlgebraicGeometry.Scheme.fppfTopology_le_fpqcTopology
