/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/Coverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# Fppf, étale and Zariski coverings are fpqc coverings

For fppf and Zariski coverings the statement is in Mathlib, as are the axioms of a site for
`AlgebraicGeometry.Scheme.fpqcPrecoverage`.

## Main results

* `AlgebraicGeometry.Scheme.etalePrecoverage_le_fpqcPrecoverage`

## References

* [Stacks Project, Tag 022C](https://stacks.math.columbia.edu/tag/022C)
* [Stacks Project, Tag 03NZ](https://stacks.math.columbia.edu/tag/03NZ)
* [Stacks Project, Tag 03PH](https://stacks.math.columbia.edu/tag/03PH)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

add_to_stacks 03NZ "the collection of fpqc coverings, whose site axioms are its \
Precoverage.HasIsos, Precoverage.IsStableUnderBaseChange and \
Precoverage.IsStableUnderComposition instances" Scheme.fpqcPrecoverage

add_to_stacks 022C "fppf coverings" Scheme.fppfPrecoverage_le_fpqcPrecoverage

/-- Every étale covering family is an fpqc covering family. -/
@[stacks 022C "étale coverings", stacks 03PH]
theorem etalePrecoverage_le_fpqcPrecoverage :
    Scheme.etalePrecoverage ≤ Scheme.fpqcPrecoverage :=
  Scheme.etalePrecoverage_le_fppfPrecoverage.trans Scheme.fppfPrecoverage_le_fpqcPrecoverage


add_to_stacks 022C "Zariski coverings" Scheme.zariskiPrecoverage_le_fpqcPrecoverage

end AlgebraicGeometry.Scheme
