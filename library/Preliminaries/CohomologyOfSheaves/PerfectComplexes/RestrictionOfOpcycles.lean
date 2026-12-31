/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RestrictionOfOpcycles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective

/-!
# Restriction to an open subspace and opcycles

The restriction to an open subspace is exact, so it commutes with the opcycles of a complex of
modules.

## Main definitions

* `AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictOpcyclesIso`: the isomorphism of the
  opcycles of the restriction with the restriction of the opcycles.

## Main results

* `isDirectSummandOfFiniteFree_opcycles_restrictComplex`:
  if the restriction of the opcycles is a direct summand of a finite free module, then so are the
  opcycles of the restriction.

## References

* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 08BL](https://stacks.math.columbia.edu/tag/08BL)
* [Stacks Project, Tag 08CP](https://stacks.math.columbia.edu/tag/08CP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace.PseudoCoherence

universe u

variable {X : RingedSpace.{u, u}}

attribute [local instance]
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits

/-- The opcycles of the restriction of a complex to `U` are the restriction of the opcycles. -/
def restrictOpcyclesIso (P : CochainComplex (OXMod.{u, u} X) ℤ) (U : Opens X.carrier) (k : ℤ) :
    HomologicalComplex.opcycles (RingedSpace.restrictComplex P U) k ≅
      (restrictModules.{u, u, u} X U).obj (HomologicalComplex.opcycles P k) :=
  ShortComplex.mapOpcyclesIso (P.sc k) (restrictModules.{u, u, u} X U)

/-- If the restriction of the opcycles of `P` to `U` is a direct summand of a finite free module,
then so are the opcycles of the restriction of `P`. -/
theorem isDirectSummandOfFiniteFree_opcycles_restrictComplex
    (P : CochainComplex (OXMod.{u, u} X) ℤ) (U : Opens X.carrier) (k : ℤ)
    (h : IsDirectSummandOfFiniteFree
      ((restrictModules.{u, u, u} X U).obj (HomologicalComplex.opcycles P k))) :
    IsDirectSummandOfFiniteFree (HomologicalComplex.opcycles (RingedSpace.restrictComplex P U) k) :=
  isDirectSummandOfFiniteFree_of_iso (restrictOpcyclesIso P U k) h

end AlgebraicGeometry.RingedSpace.PseudoCoherence

end
