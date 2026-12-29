/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/WeilDivisorClass/FirstChernClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.PicardGroup.Basic

/-!
# The first Chern class of an invertible module

Let `X` be a locally Noetherian integral scheme. The Weil divisor class of an invertible sheaf
of `𝒪_X`-modules depends only on its isomorphism class, so it defines a map from the Picard
group of `X` to the Weil divisor class group `Cl(X)`. This file constructs that map and
characterizes it on the class of an invertible module.

## Implementation notes

**Where the additivity comes from.** Stacks 0BE7 is the *group homomorphism* `Pic(X) → Cl(X)`,
and the source obtains it from Tag 02SL: the Weil divisor class of `L ⊗_{𝒪_X} N` is the sum of
the Weil divisor classes of `L` and `N`. That is
`AlgebraicGeometry.weilDivisorClassOfInvertibleSheaf_tensorObj`, and it is the only input the
homomorphism needs beyond what this file proves on its own: the map is well defined on
isomorphism classes, by `AlgebraicGeometry.weilDivisorClassOfInvertibleSheaf_congr`, and
`AlgebraicGeometry.weilDivisorClassOfPicardClass_picardClass` characterizes it on classes of
invertible modules.

**Which invertibility.** The Picard group is built on
`DCAG.SheafOfModules.IsInvertible` and the Weil divisor class of Tag 0BE6 on
`AlgebraicGeometry.SheafOfModules.IsInvertible`; the two are exchanged by
`DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry`, the existing bridge, and no new one
is introduced.

**Which Picard group.** The development carries three constructions of the Picard group, all
tagged 01CX. This file uses `DCAG.SheafOfModules.PicardGroup` of
`library/Preliminaries/SheavesOfModules/PicardGroup/Basic.lean`, the only one with the class API the
construction needs: `picardClass`, `picardClass_eq_iff` — equality of classes is exactly
isomorphism, which is what well-definedness is read from — and `picardClass_tensorSheaf`.

## References

* [Stacks Project, Tag 0BE7](https://stacks.math.columbia.edu/tag/0BE7)
* [Stacks Project, Tag 02SL](https://stacks.math.columbia.edu/tag/02SL)
* [Stacks Project, Tag 0BE6](https://stacks.math.columbia.edu/tag/0BE6)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/
@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

/-- The abelian group structure of the Picard group of a scheme, spelled at the structure
sheaf of the scheme so that instance synthesis finds it throughout this file. -/
noncomputable local instance schemePicardGroupAddCommGroup :
    AddCommGroup (DCAG.SheafOfModules.PicardGroup X.sheaf.obj X.ringCatSheaf.property) :=
  DCAG.SheafOfModules.instAddCommGroupPicardGroup X.sheaf.obj X.ringCatSheaf.property

end AlgebraicGeometry

end
