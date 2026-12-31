/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/HigherDegree/ComplementSheafCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cohomology.ColimitsHigherDirect.CohomologyOfOpen
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension

/-!
# The cohomology of a module over an open subscheme

## Main definitions

* `DCAG.LocalCohomology.hgroupRestrictIso`: the cohomology of a module over an open `V` is the
  cohomology of its restriction to the open subscheme `V`.

## References

* [Stacks Project, Tag 01E1](https://stacks.math.columbia.edu/tag/01E1)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] AddCommGrpCat.hasLimitsOfSize

universe u

namespace DCAG.LocalCohomology

/-! ### Cohomology on an open subscheme -/

/-- **The cohomology of a module on a scheme over an open `V` is the cohomology of its restriction
to the open subscheme `V`** ([Stacks, Tag 01E1]). Here `Hgroup` is the right derived functor of the
sections over an open.

This is `AlgebraicGeometry.cohomologyOverNatIsoRestriction`, read through two definitional
identifications: `DCAG.Cohomology.ModuleComparison.evaluationCompForgetIso` says that the
functor whose right derived functors `DCAG.Cohomology.Hfunctor` takes *is* module-valued
sections followed by the forgetful functor, and
`DCAG.AlgebraicGeometry.SchemeHigherDirectImage.restrictFunctor_eq_moduleRestriction` says
that Mathlib's restriction of modules to an open subscheme is the ringed-space restriction the
former is stated for. -/
def hgroupRestrictIso (X : Scheme.{u}) (V : X.Opens) (n : ℕ) (G : X.Modules) :
    Hgroup X.ringCatSheaf V n G ≅
      Hgroup (V : Scheme).ringCatSheaf ⊤ n ((Scheme.Modules.restrictFunctor V.ι).obj G) := by
  rw [DCAG.AlgebraicGeometry.SchemeHigherDirectImage.restrictFunctor_eq_moduleRestriction]
  exact (AlgebraicGeometry.cohomologyOverNatIsoRestriction
    (asRingSheafedSpace X.toRingedSpace) V n).app G

end DCAG.LocalCohomology

end
