/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProEtale/Site/Limits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Preliminaries.Tags.StacksAttribute

/-!
# Fibre products and final objects in a slice category

For an object `X` of a category, the slice category over `X` has the connected limits of the
category, and the identity of `X` is its final object. Both are Mathlib's; this file has their tags.

## References

* [Stacks Project, Tag 098M](https://stacks.math.columbia.edu/tag/098M)
-/

add_to_stacks 098M "parts (1) and (2), slices: limits agree with the underlying category"
  CategoryTheory.Over.createsLimitsOfShapeForgetOfIsConnected
add_to_stacks 098M "parts (1) and (2), slices: connected limits exist"
  CategoryTheory.Over.hasLimitsOfShape_of_isConnected
add_to_stacks 098M "part (3), final object of a slice"
  CategoryTheory.Over.mkIdTerminal
