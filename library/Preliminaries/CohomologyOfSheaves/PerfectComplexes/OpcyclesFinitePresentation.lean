/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/OpcyclesFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SheavesOfModules.Sheaves.RecoveryExtend.FiniteLocallyFreeRetract
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk

/-!
# The opcycles of a strictly perfect complex are of finite presentation

## Main results

* `DCAG.Cohomology.OpcyclesFinitePresentation.isFinitePresentation_of_isDirectSummandOfFiniteFree`:
  a direct summand of a finite free module is of finite presentation.
* `DCAG.Cohomology.OpcyclesFinitePresentation.isFinitePresentation_opcycles`: the opcycles
  `Coker(P^{a-1} ⟶ P^a)` of a strictly perfect complex are of finite presentation.

## References

* [Stacks Project, Tag 08CP](https://stacks.math.columbia.edu/tag/08CP)
* [Stacks Project, Tag 08BL](https://stacks.math.columbia.edu/tag/08BL)
* [Stacks Project, Tag 0H96](https://stacks.math.columbia.edu/tag/0H96)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open StrictlyPerfect

namespace DCAG.Cohomology.OpcyclesFinitePresentation

universe u

variable {X : RingedSpace.{u, u}}

/-- A direct summand of a finite free `O_X`-module is of finite presentation. -/
theorem isFinitePresentation_of_isDirectSummandOfFiniteFree {M : OXMod.{u, u} X}
    (hM : IsDirectSummandOfFiniteFree M) : M.IsFinitePresentation := by
  obtain ⟨n, ⟨σ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract M).1 hM
  let ρ := σ.trans (finiteFreeIsoFree X n).retract
  exact DCAG.SheafOfModules.SliceFinite.isFinitePresentation_of_presentation (M := M)
    (DCAG.SheafOfModules.presentationOfRetractFree.{u} (I := ULift.{u} (Fin n))
      ρ.i ρ.r ρ.retract)

/-- Every term of a strictly perfect complex is of finite presentation. -/
theorem isFinitePresentation_X {P : CochainComplex (OXMod.{u, u} X) ℤ}
    (hP : IsStrictlyPerfect P) (i : ℤ) : (P.X i).IsFinitePresentation :=
  isFinitePresentation_of_isDirectSummandOfFiniteFree (hP.directSummand i)

/-- The opcycles `Coker(P^{a-1} ⟶ P^a)` of a strictly perfect complex `P` are of finite
presentation. -/
theorem isFinitePresentation_opcycles {P : CochainComplex (OXMod.{u, u} X) ℤ}
    (hP : IsStrictlyPerfect P) (a : ℤ) :
    (HomologicalComplex.opcycles P a).IsFinitePresentation := by
  have _ : (P.X a).IsFinitePresentation := isFinitePresentation_X hP a
  have _ : (P.X (a - 1)).IsFinitePresentation := isFinitePresentation_X hP (a - 1)
  have _ : (cokernel (P.d (a - 1) a)).IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_cokernel (P.d (a - 1) a)
  have e : cokernel (P.d (a - 1) a) ≅ HomologicalComplex.opcycles P a :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (P.d (a - 1) a))
      (P.opcyclesIsCokernel (a - 1) a (by rw [CochainComplex.prev]))
  exact (SheafOfModules.isFinitePresentation (structureSheafOfRings X)).prop_of_iso e
    inferInstance

end DCAG.Cohomology.OpcyclesFinitePresentation

end
