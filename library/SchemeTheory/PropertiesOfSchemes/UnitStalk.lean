/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/UnitStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.SectionTransport

/-!
# The stalk of the unit module is the local ring

On a scheme `X` the structure sheaf, read as a sheaf of modules over itself, is
`SheafOfModules.unit X.ringCatSheaf`. Its stalk at a point is taken in `AddCommGrpCat`, because
that is the category the underlying presheaf of a sheaf of modules is valued in, whereas the
local ring `𝒪_{X, x}` is the stalk of `X.presheaf` taken in `CommRingCat`. The two are not the
same object and instance search does not pass between them, so a submodule of the one cannot be
compared with an ideal of the other until they are identified.

This file identifies them, by multiplication by the germ of the unit section: the map
`r ↦ r · 1` from the local ring to the stalk of the unit module is an isomorphism of modules
over the local ring, and it carries the germ of a section of `𝒪_X` to the germ of that same
section read in the unit module.

## Main definitions

* `DCAG.UnitStalk.unitModule`: the structure sheaf as a module over itself, at the declared
  type `AlgebraicGeometry.Scheme.Modules`.

## Implementation notes

The identification is built in the direction `𝒪_{X, x} ⟶ (unit module)_x` on purpose: in that
direction it is multiplication by a single element, so it is manifestly linear and needs no
choice of germ representatives, whereas the other direction would have to be defined by picking
a representative of each element of the stalk. Both halves of bijectivity are then one germ
computation each: surjectivity because `g · 1 = g` on sections, and injectivity because a
section whose germ vanishes in the unit module restricts to zero on a neighbourhood, and
restriction in the unit module *is* restriction in the structure sheaf — the carriers and the
restriction maps agree definitionally, and only the ambient category differs. That definitional
agreement is recorded as `DCAG.UnitStalk.unitModule_presheaf_map` and is what lets
`TopCat.Presheaf.germ_eq` on one side feed `TopCat.Presheaf.germ_ext` on the other.

The module structure on the stalk of a sheaf of modules over the stalk of the structure sheaf is
Mathlib's `PresheafOfModules.germ_smul` instance, found because `X.ringCatSheaf.obj` is
syntactically `X.presheaf ⋙ forget₂ CommRingCat RingCat`. `unitModule` is an `abbrev` with
declared type `X.Modules` rather than a type ascription on the term, because
`AlgebraicGeometry.Scheme.Modules` is a `def` and instance search re-infers the type from the
term.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.UnitStalk

variable (X : Scheme.{u})

/-- The structure sheaf read as a sheaf of modules over itself, at the declared type
`AlgebraicGeometry.Scheme.Modules`. -/
abbrev unitModule : X.Modules := SheafOfModules.unit X.ringCatSheaf

end DCAG.UnitStalk

end
