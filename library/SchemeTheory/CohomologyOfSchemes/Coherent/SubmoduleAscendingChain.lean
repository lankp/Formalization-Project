/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/SubmoduleAscendingChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.AscendingChain
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.SubmoduleKernel

/-!
# The ascending chain condition for embedded quasi-coherent submodules

On a Noetherian scheme an ascending chain of quasi-coherent subobjects of a coherent sheaf of
modules eventually stabilizes; that is [Stacks, Tag 01Y8], proved in
`SchemeTheory.CohomologyOfSchemes.Coherent.AscendingChain` for chains of categorical
subobjects. Its consumers, however, present their submodules as *embedded* ones — families of
submodules of the modules of sections, stable under restriction — and need the conclusion as an
equality of those families, section by section, not as an equality of subobjects.

This file supplies the translation. A submodule `N` of `F` presents the subobject
`Subobject.mk N.ι`, that assignment is monotone, and it *reflects* the order: an inclusion of the
presented subobjects is already an inclusion of the submodules. Hence it is injective, and the
ascending chain condition transfers verbatim.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.Submodule.toSubobject` — the subobject of `F` presented by a
  submodule of `F`.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf` whose
categorical instances are separate declarations, so `SheafOfModules.Submodule.ι` — whose source is
stated at the generic spelling — has no `Mono` instance available at `X.Modules`, and
`Subobject.mk` cannot be applied to it. Everything here is therefore phrased with
`AlgebraicGeometry.SheafOfModules.Submodule.ιModules`, the re-export of the inclusion with its
source ascribed at `X.Modules`; `homOfLEModules` is the corresponding re-export of
`SheafOfModules.Submodule.homOfLE`.

Order reflection is the only step with mathematical content, and it is the evaluation of
`Subobject.ofMkLEMk` on sections: the comparison map `k` of the two presentations satisfies
`k ≫ N₂.ι = N₁.ι`, and both inclusions act on sections as the inclusion of a submodule into its
ambient module, so the image of a section of `N₁` under `k` is that section again, now witnessed
as a section of `N₂`.

## References

* [Stacks Project, Tag 01Y8](https://stacks.math.columbia.edu/tag/01Y8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules.Submodule

noncomputable section

variable {X : Scheme.{u}} {F : X.Modules}

/-- The subobject of `F` presented by a submodule of `F`. -/
noncomputable def toSubobject (N : F.Submodule) : Subobject F :=
  Subobject.mk N.ιModules

end

end AlgebraicGeometry.SheafOfModules.Submodule

end
