/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FinitePresentationWitness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.Divisors.ReflexiveHull.UnitDual
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# Witnesses for finite presentation of a sheaf of modules

`SheafOfModules.IsFinitePresentation` is a hypothesis of a large family of results, and its
single field is an existential over `SheafOfModules.QuasicoherentData`, so nothing about the
class itself says that any sheaf of modules satisfies it. This file registers the structure
sheaf and the finite free sheaves as instances of the class, so that `inferInstance` answers
for them, and feeds those witnesses to consumers of the class in order to exhibit non-trivial
conclusions drawn through it.

## Main results

* `isFinitePresentation_unit`, `isFinitePresentation_free`: the structure sheaf of a scheme and
  the free sheaves on a finite index type are of finite presentation. These are the
  theorems `DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit` and
  `DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite`, registered as
  instances.
* `isFinitePresentation_dualSheaf_unitModule`: the dual of the structure sheaf is of finite
  presentation, through the identification `𝒪_X^∨ ≅ 𝒪_X`.

## Implementation notes

The last three results exist to show that the hypothesis sets of their sources are satisfiable,
and that the first of them is satisfiable *jointly*: Tag 0AY3 as formalized in
`library/SchemeTheory/Divisors/ReflexiveStalk/Basic.lean` asks for finite presentation of
`F` **and** of `F^∨`, and dropping either binder makes the statement below fail to elaborate
with `synthInstanceFailed`, so neither is redundant and the pair is discharged here by two
different arguments. `𝒪_X` is a witness for both at once because its dual is itself
(`DCAG.AlgebraicGeometry.ReflexiveModules.unitDualIso`); the finite free sheaves witness the
single-hypothesis consumers but not this one, since no identification of the dual of
`SheafOfModules.free ι` is in the library.

`DCAG.AlgebraicGeometry.ReflexiveModules.unitModule` is the structure sheaf written at the
type `X.Modules`, which is the spelling the reflexivity chain uses; it is interchangeable with
`SheafOfModules.unit X.ringCatSheaf` at argument positions, which is why the instance registered
at the latter spelling also serves the former.

No `stacks` attribute is attached to any declaration here. Each of the three derived statements
is one particular instance of a tag that is already carried by the general theorem it is
obtained from — 0AY3 by `isReflexive_iff_forall_modStalk`, 01BN by
`DCAG.SheafOfModules.nonempty_localPresentation` and 01ZR (1) by
`DCAG.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_qcqs`
— and a specialisation of a tag to one object is not the tag.

## References

* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
* [Stacks Project, Tag 01BN](https://stacks.math.columbia.edu/tag/01BN)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.SheafOfModules.SheafHomStalk

universe u

namespace DCAG.AlgebraicGeometry.FinitePresentationWitness

/-! ### The witnesses -/

/-- The free sheaf of modules on a finite index type is of finite presentation, as an instance.
This is `DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite`. -/
instance isFinitePresentation_free (X : Scheme.{u}) (ι : Type u) [Finite ι] :
    (SheafOfModules.free (R := X.ringCatSheaf) ι).IsFinitePresentation :=
  ModuleLimits.isFinitePresentation_free_of_finite X ι

/-- The structure sheaf of a scheme, viewed as a module over itself, is of finite presentation,
as an instance. This is `DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit`. -/
instance isFinitePresentation_unit (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
  ModuleLimits.isFinitePresentation_unit X

/-- The dual of the structure sheaf is of finite presentation: it is the structure sheaf, by
`DCAG.AlgebraicGeometry.ReflexiveModules.unitDualIso`, and finite presentation only depends on
the isomorphism class. -/
instance isFinitePresentation_dualSheaf_unitModule (X : Scheme.{u}) :
    (dualSheaf (unitModule X)).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso (unitDualIso X).symm
    (ModuleLimits.isFinitePresentation_unit X)

end DCAG.AlgebraicGeometry.FinitePresentationWitness

end
