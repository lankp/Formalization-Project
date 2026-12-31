/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UnitFinitePresentationSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite

/-!
# The structure sheaf is of finite presentation

The universes of the site and of the rings are independent.

## Main definitions

* `DCAG.SheafOfModules.Site.freePresentation`: the presentation of a free sheaf of modules without
  relations.

## Main results

* `DCAG.SheafOfModules.Site.unit_isFinitePresentation`: the structure sheaf is of finite
  presentation.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules

universe t v u

namespace DCAG.SheafOfModules.Site


section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- The presentation of a free sheaf of modules by its basis, without relations. -/
noncomputable def freePresentation (I : Type t) :
    (free (R := R) I).Presentation where
  generators := free.generatingSections I
  relations := Site.zeroGeneratingSections (isZero_kernel_of_mono _)

/-- On a finite index type, the tautological presentation of `free I` is finite. -/
instance freePresentation_isFinite (I : Type t) [Finite I] :
    (freePresentation (R := R) I).IsFinite where
  isFiniteType_generators := ⟨by exact inferInstanceAs (Finite I)⟩
  isFiniteType_relations := by
    exact inferInstanceAs
      (Site.zeroGeneratingSections (M := kernel (free.generatingSections (R := R) I).π)
        (isZero_kernel_of_mono _)).IsFiniteType

/-- The free sheaf of modules on a one-element index type is the sheaf of rings itself. -/
noncomputable def freePUnitIso : free (R := R) PUnit.{t + 1} ≅ unit R :=
  coproductUniqueIso (fun _ : PUnit.{t + 1} ↦ unit R)

/-- The tautological presentation of the sheaf of rings as a module over itself, obtained from
`DCAG.SheafOfModules.Site.freePresentation` on a one-element index type. -/
noncomputable def unitPresentation : (unit R).Presentation :=
  (freePresentation PUnit.{t + 1}).ofIsIso freePUnitIso.hom

/-- The tautological presentation of `unit R` is finite. -/
instance unitPresentation_isFinite : (unitPresentation (R := R)).IsFinite := by
  exact inferInstanceAs
    ((freePresentation PUnit.{t + 1}).ofIsIso (freePUnitIso (R := R)).hom).IsFinite

section Global

variable [Limits.HasBinaryProducts C] [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{t}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- The presentation of the restriction of the structure sheaf to the slice over `Y`. -/
noncomputable def unitOverPresentation {R : Sheaf J RingCat.{t}} (Y : C) :
    ((unit R).over Y).Presentation :=
  (unitPresentation (R := R.over Y)).ofIsIso (FiniteTypeKernel.unitOverIso Y).hom

/-- The presentation of the restriction of `unit R` to the slice site over `Y` is finite. -/
instance unitOverPresentation_isFinite {R : Sheaf J RingCat.{t}} (Y : C) :
    (unitOverPresentation (R := R) Y).IsFinite := by
  exact inferInstanceAs
    ((unitPresentation (R := R.over Y)).ofIsIso
      (FiniteTypeKernel.unitOverIso (R := R) Y).hom).IsFinite

/-- The quasi-coherent datum presenting `unit R` on the trivial covering of the site by all of
its objects. -/
noncomputable def unitQuasicoherentData : (unit R).QuasicoherentData where
  I := C
  X := id
  coversTop _ := GrothendieckTopology.covering_of_eq_top J <| by
    rw [Sieve.ext_iff]
    intro _ f
    simp [Sieve.top_apply]
  presentation Y := unitOverPresentation Y

/-- Every presentation in `DCAG.SheafOfModules.Site.unitQuasicoherentData` is finite. -/
instance unitQuasicoherentData_isFinitePresentation {R : Sheaf J RingCat.{t}} :
    (unitQuasicoherentData (R := R)).IsFinitePresentation where
  isFinite_presentation Y := by exact unitOverPresentation_isFinite _

/-- The sheaf of rings, regarded as a module over itself, is of finite presentation, hence also
quasi-coherent and of finite type. -/
instance unit_isFinitePresentation : (unit R).IsFinitePresentation :=
  ⟨unitQuasicoherentData, unitQuasicoherentData_isFinitePresentation⟩

end Global

end Site

end DCAG.SheafOfModules.Site

end
