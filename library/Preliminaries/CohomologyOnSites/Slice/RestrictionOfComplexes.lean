/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/RestrictionOfComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.Functor
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Restriction of complexes of modules to a slice of a ringed site

Let `(C, O)` be a ringed site and `U` an object of `C`. The restriction of sheaves of `O`-modules to
`C/U` is additive, so it takes a complex of `O`-modules to a complex of `O|_U`-modules.

## Main definitions

* `AlgebraicGeometry.RingedSite.restrictComplex`: the restriction `K|_U` of a complex `K` of
  `O`-modules.

## Main results

* `SheafOfModules.overFunctor_additive`: the restriction of sheaves of modules is additive.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public section

open CategoryTheory

universe w v u m

namespace SheafOfModules

/-- The restriction of sheaves of modules to a slice of the site is additive. -/
instance overFunctor_additive {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) (U : C) : (overFunctor.{m} R U).Additive where
  map_add := by intros; rfl

end SheafOfModules

namespace AlgebraicGeometry.RingedSite

/-- The restriction `K|_U` of a complex `K` of `O`-modules to the site `C/U`. -/
noncomputable abbrev restrictComplex (X : RingedSite.{u, v, w})
    (K : CochainComplex (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (U : X.C) :
    CochainComplex (SheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) ℤ :=
  ((SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K

end AlgebraicGeometry.RingedSite

end
