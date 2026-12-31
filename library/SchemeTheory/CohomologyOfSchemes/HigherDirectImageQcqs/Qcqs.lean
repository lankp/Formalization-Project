/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImageQcqs/Qcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import Preliminaries.Topology.OpensMapFinal
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.HomologicalAlgebra.Subobject.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes

/-!
# Quasi-coherence of higher direct images, for Mathlib's derived functors

The higher direct images of a quasi-coherent module along a quasi-compact and quasi-separated
morphism of schemes are quasi-coherent, for the functors `CategoryTheory.Functor.rightDerived`.

* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived`: the statement above.
* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_of_isProper`: the case
  of a proper morphism.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.HigherDirectImageQcoh

/-- The higher direct images of a quasi-coherent module along a quasi-compact and quasi-separated
morphism of schemes are quasi-coherent, for Mathlib's right derived functors. -/
instance isQuasicoherent_rightDerived {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsQuasicoherent :=
  (ProperHigherDirectImageQcoh.isQuasicoherent_rightDerived_iff f F i).mpr
    (isQuasicoherent_higherDirectImage f F i)

/-- The higher direct images of a quasi-coherent module along a proper morphism are quasi-coherent.
-/
@[stacks 0EX4 "quasi-coherence"]
instance isQuasicoherent_rightDerived_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsQuasicoherent :=
  isQuasicoherent_rightDerived f F i

end DCAG.AlgebraicGeometry.HigherDirectImageQcoh

end
