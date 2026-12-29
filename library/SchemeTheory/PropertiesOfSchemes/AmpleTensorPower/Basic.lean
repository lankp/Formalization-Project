/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTensorPower/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.TensorPower
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import Preliminaries.Tags.StacksAttribute

/-!
# Tensor powers of tensor powers and their nonvanishing opens

Let `X` be a ringed space and `L` an invertible module sheaf on it. This file proves
`(L^{⊗ n})^{⊗ k} ≅ L^{⊗ (n k)}`, identifies the nonvanishing opens of a global section and of its
powers, `X_{s^k} = X_s`, and ascribes the integer tensor powers of an invertible module sheaf on a
scheme at `X.Modules`. These are the facts behind Stacks Tag 01PT, that `L` is ample exactly when a
positive tensor power `L^{⊗ n}` is, which is `AlgebraicGeometry.isAmple_iff_tensorPower_isAmple`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorPowerModules`: the integer tensor power of Tag 01CU
  ascribed at `X.Modules`, which is the spelling `IsAmple` is stated for.

## Main results

* `DCAG.SheafOfModules.nonvanishingOpen_sectionsMap`: the nonvanishing open of a global section
  is invariant under an isomorphism of invertible module sheaves.

## Implementation notes

The comparison `(L^{⊗ n})^{⊗ k} ≅ L^{⊗ (n k)}` is stated as `Nonempty`: it is read off the
Picard group (`DCAG.SheafOfModules.Invertible.picardClass_tensorPowerModule'` and
`DCAG.SheafOfModules.picardClass_eq_iff`) rather than built by induction. Its target exponent
is a separate argument `t` with `n * k = t` supplied as an equation, rather than being written
`n * k`.

`tensorPowerModules` is an `abbrev` whose declared type is `X.Modules`: `IsAmple X M` needs
`M : X.Modules` together with an invertibility instance for it, and
`tensorPower X.toRingedSpace.presheaf _ L n` is only *definitionally* an object of `X.Modules`, so
with that spelling the instance is not found. `DCAG.SheafOfModules.Invertible.tensorPowerModule'`
does the same at `SheafOfModules (structureSheafRing X)` for a ringed space, and
`DCAG.SheafOfModules.Invertible.tensorPowerModule` at `X.ringCatSheaf`.

## References

* [EGA II, Proposition 4.5.6(i)]
* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing
  (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x)]

/-- The nonvanishing open of a global section transported along an isomorphism of invertible
module sheaves is the nonvanishing open of the section:
`DCAG.SheafOfModules.nonvanishingLocus_sectionsMap` as an equality of opens. -/
theorem nonvanishingOpen_sectionsMap
    {L M : _root_.SheafOfModules.{u} (structureSheafRing X)}
    [IsInvertible X.presheaf (structureSheafRing X).property L]
    [IsInvertible X.presheaf (structureSheafRing X).property M]
    (e : L ≅ M) (s : L.sections) :
    nonvanishingOpen M (_root_.SheafOfModules.sectionsMap e.hom s) = nonvanishingOpen L s :=
  Opens.ext (nonvanishingLocus_sectionsMap X e s)

namespace Invertible

variable (L : _root_.SheafOfModules.{u} (structureSheafRing X))
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property L]

/-- Every integer tensor power of an invertible module sheaf is invertible, in the class
`AlgebraicGeometry.SheafOfModules.IsInvertible` and at the ascribed spelling
`tensorPowerModule'`. The sibling `isInvertible_tensorPowerModule'` is the same statement for
the other of the two invertibility classes of Tag 01CS. -/
instance algebraicGeometryIsInvertible_tensorPowerModule' (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property
      (tensorPowerModule' L n) :=
  tensorPower_isInvertible X.presheaf (structureSheafRing X).property L n

end Invertible

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

/-- The `n`-th integer tensor power of an invertible module sheaf on a scheme, ascribed at
`X.Modules` and at the spelling of the sheaf of rings that `IsAmple` is stated for. -/
noncomputable abbrev tensorPowerModules {X : Scheme.{u}} (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L] (n : ℤ) : X.Modules :=
  DCAG.SheafOfModules.Invertible.tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L n

/-- Every integer tensor power of an invertible module sheaf on a scheme is invertible, at the
ascribed spelling `tensorPowerModules`. -/
instance algebraicGeometryIsInvertible_tensorPowerModules {X : Scheme.{u}} (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L] (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property (tensorPowerModules L n) :=
  DCAG.SheafOfModules.Invertible.tensorPower_isInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L n

end AlgebraicGeometry.Scheme.Modules

end
