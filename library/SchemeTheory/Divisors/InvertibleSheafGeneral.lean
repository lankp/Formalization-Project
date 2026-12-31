/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/InvertibleSheafGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Basic

/-!
# Invertible modules on a scheme

The two conditions of invertibility for a module on a scheme, over the structure presheaf and over
the structure sheaf, agree.

## Main results

* `AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule`

## References

* [Stacks Project, Tag 0AYM](https://stacks.math.columbia.edu/tag/0AYM)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0AYL](https://stacks.math.columbia.edu/tag/0AYL)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 05AF](https://stacks.math.columbia.edu/tag/05AF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample

universe u

namespace AlgebraicGeometry.InvertibleSheafGeneral

variable {X : Scheme.{u}}

/-- A module that is invertible over the structure presheaf is invertible over the structure sheaf.
-/
theorem isInvertible_of_isInvertibleModule (M : X.Modules) [IsInvertibleModule X M] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := ‹_›

end AlgebraicGeometry.InvertibleSheafGeneral

end
