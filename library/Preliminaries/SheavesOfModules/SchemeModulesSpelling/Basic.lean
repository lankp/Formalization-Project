/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeModulesSpelling/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Mathlib.CategoryTheory.HomCongr
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import Preliminaries.ModulesOnSites.Sheaf.NonvanishingSections.TensorRestriction
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.SheavesOfModules.TensorSheafSpellingIso.Basic

/-!
# The graded section ring of an invertible module on a scheme

## Main results

* `DCAG.SchemeModulesSpelling.sectionRingGradedRing`: the graded ring structure on
  `⨁ₙ Γ(X, M^{⊗ n})`.
* `DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing`: the section ring is internally graded.

## Implementation notes

The instances are scoped: they restate general ones that instance search does not find, because
their hypothesis is over `TensorSheafification.structureSheaf`.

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

variable (X : Scheme.{u})

section GradedCalculus

open DCAG.SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

variable (M N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- The graded ring structure on the section ring `⨁ₙ Γ(X, M^{⊗ n})`. -/
scoped instance sectionRingGradedRing : DirectSum.GCommRing
    (fun n : ℕ ↦ (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) M
      (n : ℤ)).val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :=
  DCAG.SheafOfModules.sectionRingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) M

/-- The section ring is internally graded by its homogeneous summands. -/
scoped instance sectionRingGradingGradedRing :
    GradedRing (sectionRingGrading (sectionSiteRing X) (sectionSiteSheaf X) M) :=
  DCAG.SheafOfModules.sectionRingGradingGradedRing (sectionSiteRing X) (sectionSiteSheaf X) M

end GradedCalculus

end DCAG.SchemeModulesSpelling

end
