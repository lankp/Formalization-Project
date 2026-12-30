/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Syntomic/BigSiteOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSite

/-!
# The big and big affine syntomic sites over a scheme

Let `B` be a big syntomic site containing a scheme `S`. Its localization at `S` is the slice site,
and its big affine syntomic site is the full subcategory of the slice on affine objects, whose
covering families are the standard syntomic ones.

## Main definitions

* `AlgebraicGeometry.BigSyntomicOver` — the big syntomic category over `S`.
* `AlgebraicGeometry.BigSyntomicOver.topology` and `AlgebraicGeometry.BigAffineSyntomic.topology` —
  the corresponding Grothendieck topologies.

## Implementation notes

The localization is the slice category `Over (B.obj S hS)` with the localized Grothendieck topology
`GrothendieckTopology.over`. The affine category is a
`CategoryTheory.ObjectProperty.FullSubcategory` of the slice. An affine family is covering exactly
when its image in the big site is covering and its underlying family of scheme morphisms is a
standard syntomic covering; since standardness is a property of a family and not of the sieve it
generates, the covering families are recorded as indexed families besides the topologies.

## References

* [Stacks Project, Tag 03X3](https://stacks.math.columbia.edu/tag/03X3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigSyntomicSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big syntomic category over `S` is the slice of the chosen big syntomic category at `S`. -/
@[stacks 03X3 "part (1), category",
  stacks 03XB "big syntomic category"]
public abbrev BigSyntomicOver := Over (B.obj S hS)

namespace BigSyntomicOver

/-- The localized Grothendieck topology of the big syntomic site. -/
@[stacks 03XB "big syntomic topology"]
public abbrev topology : GrothendieckTopology (BigSyntomicOver B S hS) :=
  B.topology.over (B.obj S hS)

end BigSyntomicOver

end AlgebraicGeometry
