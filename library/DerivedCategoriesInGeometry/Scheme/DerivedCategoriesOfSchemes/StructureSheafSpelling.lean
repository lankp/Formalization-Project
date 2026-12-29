/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/StructureSheafSpelling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands

/-!
# The two spellings of the sheaf of rings of a scheme, and how to cross between them

`DCAG.StrictlyPerfect.structureSheafOfRings X`, for `X` a ringed space, and
`AlgebraicGeometry.Scheme.ringCatSheaf X`, for `X` a scheme, have the same body
`(sheafCompose _ (forget₂ CommRingCat RingCat)).obj X.sheaf`. Consequently
`DCAG.StrictlyPerfect.OXMod X.toRingedSpace` and
`AlgebraicGeometry.SheafOfModules X.ringCatSheaf` are the *same type*, carrying the *same*
category and abelian instances, and `structureSheafOfRings_toRingedSpace` below is `rfl`.

What is not the same is their behaviour under typeclass synthesis: `ringCatSheaf` is an `abbrev`
and so reducible, while `structureSheafOfRings` is a plain `def` and so semireducible, and
instance search unfolds only at reducible transparency. A hypothesis
`HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)` is therefore *not* found by
`inferInstance` when `HasDerivedCategory.{w} (OXMod X.toRingedSpace)` is wanted, and conversely.
This is the recurring wall between the pseudo-coherence material, which is stated over
`structureSheafOfRings`, and Mathlib's `tilde` API, which lands in `ringCatSheaf`.

A *lemma* cannot dissolve that wall, because instance synthesis cannot consult a lemma. What does
dissolve it, with no `set_option` and no change to either definition, is to move the instance
across as a **term**: a type ascription is checked at default transparency, where the two
spellings are interchangeable. `hasDerivedCategoryOxMod` and
`hasDerivedCategorySheafOfModules` below are that move, named so it can be used as
`letI := hasDerivedCategoryOxMod ‹_›` at the crossing point.

## Main results

* `DCAG.DerivedQCoh.hasDerivedCategoryOxMod` and
  `DCAG.DerivedQCoh.hasDerivedCategorySheafOfModules`: a chosen derived category for one
  spelling is one for the other.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe w u

namespace DCAG.DerivedQCoh

variable (X : Scheme.{u})

/-- A chosen derived category for `SheafOfModules X.ringCatSheaf` is one for
`OXMod X.toRingedSpace`. Instance search does not make this step, because
`DCAG.StrictlyPerfect.structureSheafOfRings` is semireducible; the term-level ascription does,
because it is checked at default transparency. -/
@[instance_reducible]
def hasDerivedCategoryOxMod
    (h : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)) :
    HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) := h

end DCAG.DerivedQCoh

end
