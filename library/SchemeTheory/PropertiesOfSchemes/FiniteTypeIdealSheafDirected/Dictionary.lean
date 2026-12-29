/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/Dictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.PropertiesOfSchemes.IdealSheafDataSubmodule

/-!
# Finite type for the two spellings of a quasi-coherent sheaf of ideals

A quasi-coherent sheaf of ideals on a scheme `X` is spelled in two ways in this library:
`AlgebraicGeometry.Scheme.IdealSheafData`, which records the ideal of sections over each affine
open, and a submodule of the structure sheaf regarded as a sheaf of modules, which is what
`AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule` produces. Each spelling carries its own
finite type condition: `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType` asks that every
one of those ideals be finitely generated, while `SheafOfModules.IsFiniteType` asks for local
generation by finitely many sections.

This file identifies the two. For a quasi-coherent sheaf of modules, finite type is exactly
finiteness of the sections over every affine open, and the sections of `I.unitSubmodule` over
an affine open are `I.ideal` there; so the two conditions say the same thing about the same
object.

## Main results

* `DCAG.FiniteTypeIdealSheaf.isFiniteType_unitSubmodule` and
  `DCAG.FiniteTypeIdealSheaf.isFiniteType_of_isFiniteType_unitSubmodule`: the two directions
  separately, the second with the module condition as an instance.

## Implementation notes

Both directions run through `Module.Finite`: finite generation of an ideal is finiteness of it
as a module (`Module.Finite.iff_fg`), and the equality of submodules
`AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_obj_affine` is crossed once, by a
rewrite. The geometric content is entirely in the two halves already available:
`DCAG.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections` for one direction
and `AlgebraicGeometry.moduleFinite_sections_on_affine` for the other.

The module structure on the sections of `I.unitSubmodule.toSheafOfModules` over an affine open
is **not** synthesizable at that spelling — the instance `Module Γ(X, U) Γ(M, U)` matches only
when the sheaf of modules is presented as a term of type `AlgebraicGeometry.Scheme.Modules`,
and the structure projections of `SheafOfModules.Submodule.toSheafOfModules` do not reduce to
that form at instance transparency. Every statement below therefore obtains the instance by
*unification* rather than synthesis: the submodule argument `N` of `Module.Finite.iff_fg` is
supplied explicitly in the first direction, and in the second the module structure arrives
through the restatement `moduleFinite_sections_affine`, whose parameter is declared at type
`AlgebraicGeometry.Scheme.Modules`. This is the `instance_reducible` issue documented at
`library/SchemeTheory/PropertiesOfSchemes/AffineExtend/Basic.lean`.

The dictionary is **not** needed to obtain [Stacks, Tag 01PG] for a sheaf of ideals: that
statement is proved natively in the `IdealSheafData` lattice as
`AlgebraicGeometry.isSupOfFinitePresentation_of_qcqs`, and is restated in the finite type
vocabulary as `DCAG.FiniteTypeIdealSheaf.iSup_isFiniteType_eq`. What the dictionary is for is
transporting the finite type hypothesis between results stated at the two spellings.

## References

* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {X : Scheme.{u}}

/-- **A finite type sheaf of ideals determines a finite type submodule of the structure
sheaf.** Over an affine open the sections of `I.unitSubmodule` are the ideal `I.ideal U`, which
is finitely generated, hence finite as a module; finite type of a quasi-coherent sheaf of
modules is detected by its sections over the affine opens. -/
theorem isFiniteType_unitSubmodule (I : X.IdealSheafData) (hI : I.IsFiniteType) :
    I.unitSubmodule.toSheafOfModules.IsFiniteType := by
  refine DCAG.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections _
    fun V ↦ (Module.Finite.iff_fg
      (N := I.unitSubmodule.toSubmodule.obj (op V.1))).mpr ?_
  rw [I.unitSubmodule_obj_affine V]
  exact hI V

end DCAG.FiniteTypeIdealSheaf

end
