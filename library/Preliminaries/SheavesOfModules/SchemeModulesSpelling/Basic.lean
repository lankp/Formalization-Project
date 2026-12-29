/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeModulesSpelling/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import Preliminaries.ModulesOnSites.Sheaf.NonvanishingSections.TensorRestriction
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.SheavesOfModules.TensorSheafSpellingIso.Basic

/-!
# Sheaves of modules on a scheme and on its underlying ringed space

An `𝒪_X`-module on a scheme `X` is written in two ways in this repository: as an object of
`AlgebraicGeometry.Scheme.Modules X`, which is `SheafOfModules X.ringCatSheaf`, and as an object
of `SheafOfModules (structureSheafRing
X.toRingedSpace)`, the spelling the tensor product of Stacks Tag 01CB and the graded section
calculus of Stacks Tags 0B5L and 0B5M are built over. The two sheaves of rings are the same term
(`DCAG.TensorSheafSpellingIso.structureSheafRing_eq_ringCatSheaf`), so the two categories are
the same type; but `AlgebraicGeometry.Scheme.Modules` is a `def`, so instance search crosses
neither direction on its own.

This file crosses it, once: finite type, finite presentation, quasi-coherence and invertibility
transport, the nonvanishing open of Stacks Tag 01CY is the same open subset on both sides, and
the tensor product sheaf is the monoidal product.

## Main results

* `DCAG.SchemeModulesSpelling.sectionRingGradedRing`,
  `DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing`,
  `DCAG.SchemeModulesSpelling.sectionModuleModule`,
  `DCAG.SchemeModulesSpelling.sectionModuleDecomposition`,
  `DCAG.SchemeModulesSpelling.sectionModuleGradedSMul` and
  `DCAG.SchemeModulesSpelling.gradedHomAwayModule`: the algebraic structures of the graded
  section calculus of Stacks Tags 01CU, 0B5L and 0B5M, at the structure-sheaf spelling of a
  scheme. Each is a `scoped instance` restating a global instance that instance search does not
  reach, because its hypothesis is stated over `TensorSheafification.structureSheaf`.

## Implementation notes

**All transports are `scoped instance`s**, as
`DCAG.NonvanishingSpelling.isInvertible_toRingedSpace` already is: a consumer turns them on
with `open scoped DCAG.SchemeModulesSpelling`, and a file that does not is untouched. The
finiteness transports come in both directions and their conclusions have the same class head as
their hypotheses, so scoping is what keeps that pair out of every importing file.

A hypothesis about an object of `X.Modules` must name the sheaf of rings, as in
`[SheafOfModules.IsFiniteType (R := X.ringCatSheaf) M]`: in an instance binder the universe
arguments of the Mathlib classes are solved before the type of `M` is looked at, and
`AlgebraicGeometry.Scheme.Modules` being a `def` they then default to `0`.

The two invertibility classes are parallel copies with the same two fields over the same
monoidal structure on presheaves of modules, so the transport is a repackaging of the
tensor-functor data; the two `TensorLeftUniversal` structures are distinct constants, which is
why the transport is a theorem and not `rfl`.

The `𝒪_{X,x}`-module structure on a stalk is named at the ringed-space spelling in Stacks Tag
01CB and at the scheme spelling elsewhere; both names are Mathlib's instance
(`DCAG.SheafOfModules.stalkModule_eq`, which is `rfl`), and transporting the submodule
`𝔪_x · M_x` across an equality of `Module` instances is done by substituting that equality in
`mem_maximalIdeal_smul_congr` rather than by rewriting, since the ambient term is not
type-correct at `implicit` transparency.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe v u w

namespace DCAG.SchemeModulesSpelling

/-! ### Invertibility -/

variable (X : Scheme.{u})

/-! ### The instances of the graded section calculus -/

section GradedCalculus

open DCAG.SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

variable (M N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- The graded ring structure on the section ring `⨁ₙ Γ(X, M^{⊗ n})`. -/
scoped instance sectionRingGradedRing : DirectSum.GCommRing
    (fun n : ℕ => (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) M
      (n : ℤ)).val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :=
  DCAG.SheafOfModules.sectionRingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) M

/-- The section ring is internally graded by its homogeneous summands. -/
scoped instance sectionRingGradingGradedRing :
    GradedRing (sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) M) :=
  DCAG.SheafOfModules.sectionRingGradingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) M

end GradedCalculus

end DCAG.SchemeModulesSpelling

end
