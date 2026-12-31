/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Smooth/BigSiteOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# The big smooth site over a scheme

## Main definitions

* `AlgebraicGeometry.BigSmoothOver`: the category of objects over `S` of a big smooth site that
  contains `S`.
* `AlgebraicGeometry.BigSmoothOver.topology`: its Grothendieck topology.

## References

* [Stacks Project, Tag 03X0](https://stacks.math.columbia.edu/tag/03X0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigSmoothSite.{u}) (S : Scheme.{u}) (hS : S.size < B.cutoff)

/-- The object of the chosen big smooth category represented by `S`. -/
abbrev BigSmoothSite.base : B.category := ⟨S, hS⟩

/-- The big smooth category over `S`: the slice of the chosen big smooth category over `S`. -/
@[stacks 03X0 "part (1), category", stacks 03XB "big smooth category"]
abbrev BigSmoothOver := Over (B.base S hS)

namespace BigSmoothOver

/-- The Grothendieck topology of the localized big smooth site over `S`. -/
@[stacks 03XB "big smooth topology"]
abbrev topology : GrothendieckTopology (BigSmoothOver B S hS) :=
  B.grothendieckTopology.over (B.base S hS)

end BigSmoothOver

end AlgebraicGeometry
