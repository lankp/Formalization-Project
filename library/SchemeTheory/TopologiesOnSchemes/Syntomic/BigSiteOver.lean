/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Syntomic/BigSiteOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSite

/-!
# The big syntomic site over a scheme

## Main definitions

* `AlgebraicGeometry.BigSyntomicOver`: the category of objects over `S` of a big syntomic site that
  contains `S`.
* `AlgebraicGeometry.BigSyntomicOver.topology`: its Grothendieck topology.

## References

* [Stacks Project, Tag 03X3](https://stacks.math.columbia.edu/tag/03X3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigSyntomicSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big syntomic category over `S` is the slice of the chosen big syntomic category at `S`. -/
@[stacks 03X3 "part (1), category", stacks 03XB "big syntomic category"]
abbrev BigSyntomicOver := Over (B.obj S hS)

namespace BigSyntomicOver

/-- The localized Grothendieck topology of the big syntomic site. -/
@[stacks 03XB "big syntomic topology"]
abbrev topology : GrothendieckTopology (BigSyntomicOver B S hS) :=
  B.topology.over (B.obj S hS)

end BigSyntomicOver

end AlgebraicGeometry
