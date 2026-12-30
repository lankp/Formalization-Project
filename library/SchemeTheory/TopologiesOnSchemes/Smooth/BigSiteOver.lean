/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Smooth/BigSiteOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# The big and big affine smooth sites of a scheme

Let `B` be a big smooth site containing a scheme `S`. This file defines the slice of `B` over `S`
and its full subcategory on affine objects, together with their covering families and Grothendieck
topologies.

## Main definitions

* `AlgebraicGeometry.BigSmoothOver`: the big smooth category over `S`, the slice of `B` over `S`.
* `AlgebraicGeometry.BigSmoothOver.topology`: the localized Grothendieck topology of `B` over `S`.
* `AlgebraicGeometry.BigAffineSmooth.topology`: the Grothendieck topology these families generate.

## References

* [Stacks Project, Tag 03X0](https://stacks.math.columbia.edu/tag/03X0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigSmoothSite.{u}) (S : Scheme.{u}) (hS : S.size < B.cutoff)

/-- The object of the chosen big smooth category represented by `S`. -/
public abbrev BigSmoothSite.base : B.category := ⟨S, hS⟩

/-- The big smooth category over `S`: the slice of the chosen big smooth category over `S`. -/
@[stacks 03X0 "part (1), category",
  stacks 03XB "big smooth category"]
public abbrev BigSmoothOver := Over (B.base S hS)

namespace BigSmoothOver

/-- The Grothendieck topology of the localized big smooth site over `S`. -/
@[stacks 03XB "big smooth topology"]
public abbrev topology : GrothendieckTopology (BigSmoothOver B S hS) :=
  B.grothendieckTopology.over (B.base S hS)

end BigSmoothOver

end AlgebraicGeometry
