/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TorsionSubsheaf/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The torsion subsheaf of a module on an integral scheme

Let `X` be an integral scheme and let `F` be an `𝒪_X`-module. A local section of `F` is
*torsion* if its germ at every point of its domain is annihilated by a nonzero element of the
local ring there. This file constructs the submodule sheaf `torsionSubsheaf F` of `F` whose
sections over an open `U` are exactly the torsion sections of `F` over `U`, and identifies it
with the supremum `torsionSubmodule F` of all submodule sheaves of `F` all of whose sections
are torsion.

The construction is elementary: because the local rings of an integral scheme are domains (an
instance of Mathlib's `AlgebraicGeometry.Scheme.FunctionField` file), the
torsion sections over a fixed open form a submodule of the sections of `F`, and the torsion
condition is stable under restriction (germs are unchanged) and local (a germ at a point of `U`
only sees a neighbourhood of that point, and a covering sieve of `U` provides one). Hence the
family of submodules of torsion sections is a `SheafOfModules.Submodule`, and it is both a
member of the above family of submodule sheaves and an upper bound for it, so it is the
supremum.

The identification with the supremum is what makes the supremum computable on sections: in
Mathlib the complete lattice structure on `SheafOfModules.Submodule` is obtained from its
infima, so `sSup` carries no sections description a priori, whereas `sInf` and `iInf` do.

## Main definitions

* `IsTorsionElement`: an element of a module annihilated by a nonzero scalar.
* `IsTorsionSection F s`: all germs of the local section `s` of `F` are torsion elements.
* `torsionSections F U`: the submodule of `Γ(F, U)` of torsion sections.
* `torsionSubsheaf F`: the submodule sheaf of `F` of torsion sections.
* `torsionSubmodule F`: the supremum of all submodule sheaves of `F` whose sections are all
  torsion.

## Implementation notes

The module structure on the stalk of an `𝒪_X`-module over the local ring is
`AlgebraicGeometry.Scheme.Modules.moduleStalkPresheaf`, imported from
`SchemeTheory.PropertiesOfSchemes.Stalk`; it only repackages Mathlib's module structure on
the stalk of a presheaf of modules so that instance search finds it for `X.Modules`, where the
structure presheaf appears as `X.ringCatSheaf.obj` rather than as `X.presheaf ⋙ forget₂ _ _`.

This file covers the first assertion of [Stacks, Tag 0AXT] only at the level of the
construction of the subsheaf and of the description of its sections; the quasi-coherence of
the torsion subsheaf, and the torsion freeness of the quotient, are not formalized here, and
therefore no stacks attribute for that tag is attached to any declaration below.

## References

* [Stacks Project, Tag 0AXT](https://stacks.math.columbia.edu/tag/0AXT)
* [Stacks Project, Tag 0AVR](https://stacks.math.columbia.edu/tag/0AVR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.TorsionSubsheaf

variable {X : Scheme.{u}}

/-- An element `m` of a module over a commutative ring is a *torsion element* if it is
annihilated by a nonzero scalar. -/
def IsTorsionElement {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) : Prop :=
  ∃ r : R, r ≠ 0 ∧ r • m = 0

end DCAG.AlgebraicGeometry.TorsionSubsheaf
